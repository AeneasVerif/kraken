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

private theorem pow64_eq : 2 ^ 64 = 18446744073709551616 := by decide
private theorem bv_add1_lt {a b : BitVec 64} (h : a.toNat < b.toNat) :
    (a + (1 : BitVec 64)).toNat = a.toNat + 1 :=
  Index64.bv64_add1_toNat (Nat.lt_of_le_of_lt h b.isLt)
private theorem bv_sub_step {a b : BitVec 64} (h : a.toNat < b.toNat) :
    b.toNat - (a + (1 : BitVec 64)).toNat < b.toNat - a.toNat := by
  rw [bv_add1_lt h]; exact Nat.sub_lt_sub_left h (Nat.lt_succ_self _)
private theorem lt_of_lt_succ_ne {k m : Nat} (hk : k < m + 1) (hne : k ≠ m) : k < m :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne
private theorem add_rot (a b c : Nat) : a + b + c = b + c + a := by
  rw [Nat.add_assoc, Nat.add_comm a]
private theorem add_sub1_comm {a b : Nat} (ha : 0 < a) : a + b - 1 = b + (a - 1) := by
  rw [Nat.add_comm, Nat.add_sub_assoc ha]
private theorem add_sub_mul_rot {s d m k : Nat} (hm : 0 < m) :
    s + d + m * k - k = d + (m - 1) * k + s := by
  rw [Nat.add_sub_assoc (Nat.le_mul_of_pos_left k hm),
    show m * k - k = (m - 1) * k by rw [Nat.sub_mul, Nat.one_mul], add_rot]
private theorem add_lt_of_add_le {a b c d : Nat} (h : a < b) (hle : c + b ≤ d) : c + a < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h c) hle
private theorem mul3_eq (n : Nat) : 3 * n = n + n + n := by
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
private theorem bv_add_chain {a b : BitVec 64} {n A B : Nat}
    (heq : a.toNat = n) (ha : a.toNat ≤ A) (hb : b.toNat ≤ B) (hAB : A + B < 2 ^ 64) :
    (a + b).toNat = n + b.toNat ∧ (a + b).toNat ≤ A + B := by
  have h := Index64.bv64_add_toNat (a := a) (b := b)
    (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) hAB)
  exact ⟨heq ▸ h, h ▸ Nat.add_le_add ha hb⟩
private theorem map_range_getD (f : Nat → Nat) (k i : Nat) (hi : i < k) :
    ((List.range k).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
private theorem mem_map_range_iff (f : Nat → Nat) (k x : Nat) :
    x ∈ (List.range k).map f ↔ ∃ i < k, f i = x := by simp only [List.mem_map, List.mem_range]
private theorem mul_le_prod {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : a * b ≤ c * d :=
  Nat.le_trans (Nat.mul_le_mul_right b h1) (Nat.mul_le_mul_left c h2)

private theorem DedupCtx.hpLenLo {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws) :
    ruqPoolHdrWords + ctx.pBV.toNat + 2 * ctx.npBV.toNat ≤ pws.length := by
  rw [ctx.hpLen, Nat.mul_comm 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right 2 _)) _
private theorem DedupCtx.hcLenLo {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws) :
    ruqCertHdrWords + ctx.npBV.toNat + 3 * ctx.mBV.toNat ≤ cws.length := by
  rw [ctx.hcLen, Nat.mul_comm 3]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right 3 _)) _
private theorem DedupCtx.cid_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {j : Nat} (hj : j < ctx.pBV.toNat) : 12 + j < pws.length :=
  add_lt_of_add_le hj (Nat.le_trans (Nat.le_add_right _ _) ctx.hpLenLo)
private theorem DedupCtx.prss_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {a : Nat} (ha : a < ctx.npBV.toNat) : ctx.prssOff.toNat + a < pws.length :=
  ctx.hprss ▸ add_lt_of_add_le ha (Nat.le_trans (Nat.le_add_right _ _)
    (by have h := ctx.hpLenLo; rwa [Nat.two_mul, ← Nat.add_assoc] at h))
private theorem DedupCtx.pk_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {a : Nat} (ha : a < ctx.npBV.toNat) : ctx.pkOff.toNat + a < pws.length :=
  ctx.hpk ▸ add_lt_of_add_le ha (by have h := ctx.hpLenLo; rwa [Nat.two_mul, ← Nat.add_assoc] at h)
private theorem DedupCtx.map_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {a : Nat} (ha : a < ctx.npBV.toNat) : 8 + a < cws.length :=
  add_lt_of_add_le ha (Nat.le_trans (Nat.le_add_right _ _) ctx.hcLenLo)
private theorem DedupCtx.rep_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {m : Nat} (hm : m < ctx.mBV.toNat) : ctx.repOff.toNat + m < cws.length :=
  ctx.hrep ▸ add_lt_of_add_le hm (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (by have h := ctx.hcLenLo; rwa [mul3_eq, ← Nat.add_assoc, ← Nat.add_assoc] at h)))
private theorem DedupCtx.drss_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {m : Nat} (hm : m < ctx.mBV.toNat) : ctx.drssOff.toNat + m < cws.length :=
  ctx.hdrss ▸ add_lt_of_add_le hm (Nat.le_trans (Nat.le_add_right _ _)
    (by have h := ctx.hcLenLo; rwa [mul3_eq, ← Nat.add_assoc, ← Nat.add_assoc] at h))
private theorem DedupCtx.dk_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {m : Nat} (hm : m < ctx.mBV.toNat) : ctx.dkOff.toNat + m < cws.length :=
  ctx.hdk ▸ add_lt_of_add_le hm
    (by have h := ctx.hcLenLo; rwa [mul3_eq, ← Nat.add_assoc, ← Nat.add_assoc] at h)
private theorem pool_supp_idx_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {a i : Nat} (ha : a < ctx.npBV.toNat) (hi : i < ctx.kcBV.toNat) :
    ctx.psuppOff.toNat + a * ctx.kcBV.toNat + i < pws.length := by
  have hmul := Nat.mul_le_mul_right ctx.kcBV.toNat ha; rw [Nat.succ_mul] at hmul
  rw [ctx.hpLen, ctx.hpsupp, Nat.mul_add, Nat.mul_comm _ 2, Nat.two_mul,
    ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc _ (a * _)]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hmul) _

private theorem cert_cset_idx_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {m t : Nat} (hm : m < ctx.mBV.toNat) (ht : t < ctx.kcBV.toNat) :
    ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t < cws.length := by
  have hmul := Nat.mul_le_mul_right ctx.kcBV.toNat hm; rw [Nat.succ_mul] at hmul
  rw [ctx.hcLen, ctx.hdcset, Nat.mul_add, Nat.mul_comm _ 3, mul3_eq,
    ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc _ (m * _)]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht _) hmul) _

private theorem DedupCtx.dcset_prev_toNat {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {m s : BitVec 64} (hmPos : 0 < m.toNat) (hmPrev : m.toNat - 1 < ctx.mBV.toNat)
    (hs : s.toNat < ctx.kcBV.toNat) :
    (ctx.dcsetOff + (m - (1 : BitVec 64)) * ctx.kcBV + s).toNat =
      ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat + s.toNat := by
  have hmM := Nat.le_trans ctx.hmNP ctx.hnpM
  have hdLe : ctx.dcsetOff.toNat ≤
      ruqCertHdrWords + ruqMaxPool + ruqMaxPool + ruqMaxPool + ruqMaxPool := by
    rw [ctx.hdcset]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left ctx.hnpM _) hmM) hmM) hmM
  have htot : ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat + s.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add hdLe (mul_le_prod (Nat.le_trans (Nat.le_of_lt hmPrev) hmM) ctx.hkcM))
      (Nat.le_trans (Nat.le_of_lt hs) ctx.hkcM)) (by decide)
  have hmul : ((m - (1 : BitVec 64)) * ctx.kcBV).toNat = (m.toNat - 1) * ctx.kcBV.toNat := by
    have hsub : (m - (1 : BitVec 64)).toNat = m.toNat - 1 :=
      Index64.bv64_sub_toNat (a := m) (b := (1 : BitVec 64)) hmPos
    rw [BitVec.toNat_mul, hsub, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) htot)]
  have h1 : (ctx.dcsetOff + (m - (1 : BitVec 64)) * ctx.kcBV).toNat =
      ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat := by
    rw [Index64.bv64_add_toNat (by rw [hmul]; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htot),
      hmul]
  rw [Index64.bv64_add_toNat (by rw [h1]; exact htot), h1]

private def dedupDcs {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws) (k : Nat) :
    List Nat :=
  (List.range (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat).map fun t =>
    (cws.getD (ctx.dcsetOff.toNat + k * ctx.kcBV.toNat + t) 0#64).toNat

private def DedupP1 {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws) : Prop :=
  ∀ j : Fin ctx.pBV.toNat, (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat < ctx.ncBV.toNat

private def DedupP2Entry {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws) (m : Nat) :
    Prop :=
  f64IsFinite (cws.getD (ctx.drssOff.toNat + m) 0#64) = true ∧
  (0 : Rat) < f64ValRat (cws.getD (ctx.drssOff.toNat + m) 0#64) ∧
  (cws.getD (ctx.dkOff.toNat + m) 0#64).toNat ≤ ctx.kcBV.toNat ∧
  StrictlySorted (dedupDcs ctx m) ∧ ∀ c ∈ dedupDcs ctx m, c < ctx.ncBV.toNat

private def DedupP3Entry {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws) (a : Nat) :
    Prop :=
  f64IsFinite (pws.getD (ctx.prssOff.toNat + a) 0#64) = true ∧
  (0 : Rat) < f64ValRat (pws.getD (ctx.prssOff.toNat + a) 0#64) ∧
  (pws.getD (ctx.pkOff.toNat + a) 0#64).toNat ≤ ctx.kcBV.toNat ∧
  (∀ i < (pws.getD (ctx.pkOff.toNat + a) 0#64).toNat,
    (pws.getD (ctx.psuppOff.toNat + a * ctx.kcBV.toNat + i) 0#64).toNat < ctx.pBV.toNat) ∧
  let ma := (cws.getD (8 + a) 0#64).toNat
  ma < ctx.mBV.toNat ∧
  f64ValRat (cws.getD (ctx.drssOff.toNat + ma) 0#64) ≤
    f64ValRat (pws.getD (ctx.prssOff.toNat + a) 0#64) ∧
  csetOf ctx.ncBV.toNat (fun j : Fin ctx.pBV.toNat => (pws.getD (12 + j.val) 0#64).toNat)
    ((List.range (pws.getD (ctx.pkOff.toNat + a) 0#64).toNat).map fun i =>
      (pws.getD (ctx.psuppOff.toNat + a * ctx.kcBV.toNat + i) 0#64).toNat) = dedupDcs ctx ma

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
    (ctx : DedupCtx pws cws) (hm : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem)
    (hP1 : DedupP1 ctx) (hP2 : ∀ m < ctx.mBV.toNat, DedupP2Entry ctx m)
    (hP2s : ∀ m : Nat, m + 1 < ctx.mBV.toNat → ShortlexLt (dedupDcs ctx m) (dedupDcs ctx (m + 1)))
    (hP3 : ∀ a < ctx.npBV.toNat, DedupP3Entry ctx a)
    (hPost : ∀ ok : Bool, (ok = true → DedupValid pws cws) → Q (ok, ()) mem) :
    wp Γ Q X (dedupLoop4Sub poolPtr certPtr ctx.npBV ctx.mBV ctx.prssOff ctx.repOff ctx.drssOff)
      mem := by
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  have hplen := ctx.hpLen; have hclen := ctx.hcLen
  have hprss := ctx.hprss; have hrep := ctx.hrep; have hdrss := ctx.hdrss
  have hnpM := ctx.hnpM; have hmNP := ctx.hmNP; have hpM := ctx.hpM; have hkcM := ctx.hkcM
  have hBig := pow64_eq; have hplenLo := ctx.hpLenLo; have hclenLo := ctx.hcLenLo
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
    · have hmEqN : m.toNat = ctx.mBV.toNat := Nat.le_antisymm hmLe hmDone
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
    · have hmLt : m.toNat < ctx.mBV.toNat := Nat.lt_of_not_ge hmDone
      sym =>
        fsteps
        · tactic => exact hFail
        · tactic => exact hFail
        · tactic => exact hFail
        · tactic => exact bv_sub_step hmLt
        · tactic =>
            have hm1 := bv_add1_lt hmLt
            refine ⟨by rw [hm1]; exact hmLt, fun k hk => ?_⟩
            rw [hm1] at hk
            by_cases hkm : k = m.toNat
            · subst hkm
              have hrepLt : m.toNat + ctx.repOff.toNat < cws.length := by
                rw [Nat.add_comm]; exact ctx.rep_lt hmLt
              let rep := cws[m.toNat + ctx.repOff.toNat]'hrepLt
              have hrepNatLt : rep.toNat < ctx.npBV.toNat := by dsimp only [rep]; assumption
              have hmapLt : rep.toNat + 8 < cws.length := by
                rw [Nat.add_comm]; exact ctx.map_lt hrepNatLt
              have hdrLt : m.toNat + ctx.drssOff.toNat < cws.length := by
                rw [Nat.add_comm]; exact ctx.drss_lt hmLt
              have hprLt : ctx.prssOff.toNat + rep.toNat < pws.length := ctx.prss_lt hrepNatLt
              have hrepD := Index64.list_getElem_eq_getD cws 0#64 hrepLt (Nat.add_comm _ _)
              have hmapEq : cws[rep.toNat + 8]'hmapLt = m := by assumption
              have hrssEq : cws[m.toNat + ctx.drssOff.toNat]'hdrLt =
                  pws[ctx.prssOff.toNat + rep.toNat]'hprLt := by assumption
              rw [← hrepD]
              refine ⟨hrepNatLt, ?_, ?_⟩
              · rw [← Index64.list_getElem_eq_getD cws 0#64 hmapLt (Nat.add_comm _ _), hmapEq]
              · rw [← Index64.list_getElem_eq_getD cws 0#64 hdrLt (Nat.add_comm _ _),
                  Index64.list_getD_eq_getElem pws 0#64 hprLt]; exact hrssEq
            · exact hSoFar k (lt_of_lt_succ_ne hk hkm)

/-! ## 4. Phase 3: Pool Bitmask Set-Equality Loop (`dedupLoop3Sub`) -/

private theorem dedup_loop3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr : BitVec 64} {pws cws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : DedupCtx pws cws) (hm : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem)
    (hP1 : DedupP1 ctx) (hP2 : ∀ m < ctx.mBV.toNat, DedupP2Entry ctx m)
    (hP2s : ∀ m : Nat, m + 1 < ctx.mBV.toNat → ShortlexLt (dedupDcs ctx m) (dedupDcs ctx (m + 1)))
    (hPost : ∀ ok : Bool, (ok = true → DedupValid pws cws) → Q (ok, ()) mem) :
    wp Γ Q X (dedupLoop3Sub poolPtr certPtr ctx.pBV ctx.npBV ctx.kcBV ctx.mBV ctx.prssOff
      ctx.pkOff ctx.psuppOff ctx.repOff ctx.drssOff ctx.dkOff ctx.dcsetOff) mem := by
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  have hplen := ctx.hpLen; have hclen := ctx.hcLen
  have hprss := ctx.hprss; have hpk := ctx.hpk; have hpsupp := ctx.hpsupp
  have hrep := ctx.hrep; have hdrss := ctx.hdrss; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hpM := ctx.hpM; have hnpM := ctx.hnpM; have hkcM := ctx.hkcM; have hmNP := ctx.hmNP
  have hBig := pow64_eq; have hplenLo := ctx.hpLenLo; have hclenLo := ctx.hcLenLo
  unfold ruqPoolHdrWords ruqCertHdrWords ruqMaxComps ruqMaxPool ruqMaxK at *
  let compId : Fin ctx.pBV.toNat → Nat := fun j => (pws.getD (12 + j.val) 0#64).toNat
  unfold dedupLoop3Sub
  refine wp_loop_inv_same (ts := [i64])
    (fun (a, ()) => a.toNat ≤ ctx.npBV.toNat ∧ ∀ b < a.toNat, DedupP3Entry ctx b)
    (fun (a, ()) => ctx.npBV.toNat - a.toNat)
    (fun J hJ => ?_) (fun J (a, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
  · rcases hinv with ⟨haLe, hSoFar⟩
    by_cases haDone : ctx.npBV.toNat ≤ a.toNat
    · have haEq : a.toNat = ctx.npBV.toNat := Nat.le_antisymm haLe haDone
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [haEq] at hSoFar
          exact dedup_loop4_wp ctx hm hP1 hP2 hP2s hSoFar hPost
    · have haLt : a.toNat < ctx.npBV.toNat := Nat.lt_of_not_ge haDone
      have hprLt : a.toNat + ctx.prssOff.toNat < pws.length := by
        rw [Nat.add_comm]; exact ctx.prss_lt haLt
      have hpkLt : a.toNat + ctx.pkOff.toNat < pws.length := by
        rw [Nat.add_comm]; exact ctx.pk_lt haLt
      have hmapLt : a.toNat + 8 < cws.length := by rw [Nat.add_comm]; exact ctx.map_lt haLt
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
            have hkaLe : ka.toNat ≤ ctx.kcBV.toNat := by
              dsimp only [ka]; exact Nat.le_of_not_lt (by assumption)
            have hmaLt : ma.toNat < ctx.mBV.toNat := by
              dsimp only [ma]; exact Nat.lt_of_not_ge (by assumption)
            have hdrLt : ctx.drssOff.toNat + ma.toNat < cws.length := ctx.drss_lt hmaLt
            have hdkLt : ctx.dkOff.toNat + ma.toNat < cws.length := ctx.dk_lt hmaLt
            let rma := cws[ctx.drssOff.toNat + ma.toNat]'hdrLt
            let kma := cws[ctx.dkOff.toNat + ma.toNat]'hdkLt
            have hrmaF : f64IsFinite rma = true := by
              have h := (hP2 ma.toNat hmaLt).1
              rwa [Index64.list_getD_eq_getElem cws 0#64 hdrLt] at h
            have hrmaLe : f64ValRat rma ≤ f64ValRat ra :=
              (fcmpLeaf_eq_rat_le hrmaF hraF).mp (by assumption)
            have hkmaLe : kma.toNat ≤ ctx.kcBV.toNat := by
              have h := (hP2 ma.toNat hmaLt).2.2.1
              rwa [Index64.list_getD_eq_getElem cws 0#64 hdkLt] at h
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
              · have hiEq : i.toNat = ka.toNat := Nat.le_antisymm hiLe hiDone
                sym =>
                  fsteps
                  · tactic => exact hFail
                  · tactic => exact bv_sub_step haLt
                  · tactic =>
                      have ha1 := bv_add1_lt haLt
                      have hseenEq : seen = ((1#64 <<< kma) - 1#64) := by assumption
                      have hdcsProps := hP2 ma.toNat hmaLt
                      have hkmaD : (cws.getD (ctx.dkOff.toNat + ma.toNat) 0#64).toNat =
                          kma.toNat := by
                        dsimp only [kma]; rw [Index64.list_getD_eq_getElem cws 0#64 hdkLt]
                      have hkaD : (pws.getD (ctx.pkOff.toNat + a.toNat) 0#64).toNat = ka.toNat := by
                        dsimp only [ka]
                        rw [← Index64.list_getElem_eq_getD pws 0#64 hpkLt (Nat.add_comm _ _)]
                      have hmaD : (cws.getD (8 + a.toNat) 0#64).toNat = ma.toNat := by
                        dsimp only [ma]
                        rw [← Index64.list_getElem_eq_getD cws 0#64 hmapLt (Nat.add_comm _ _)]
                      have hsort : StrictlySorted dcs := by
                        have h := hdcsProps.2.2.2.1; dsimp only [dedupDcs] at h
                        simpa only [hkmaD] using h
                      have hbnd : ∀ c ∈ dcs, c < ctx.ncBV.toNat := by
                        have h := hdcsProps.2.2.2.2; dsimp only [dedupDcs] at h
                        simpa only [hkmaD] using h
                      let pSuppA := (List.range ka.toNat).map fun r =>
                        (pws.getD (ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat + r) 0#64).toNat
                      have hcsetEq : dcs = csetOf ctx.ncBV.toNat compId pSuppA := by
                        refine eq_csetOf_of_strictlySorted_mem hsort hbnd ?_ ?_
                        · intro j hj; rw [mem_map_range_iff] at hj
                          obtain ⟨r, hrLt, rfl⟩ := hj; exact hSubSoFar r (hiEq ▸ hrLt)
                        · intro c hc; rw [mem_map_range_iff] at hc
                          obtain ⟨t, htLt, rfl⟩ := hc
                          have hbit : seen.getLsbD t = true := by
                            rw [hseenEq]
                            exact bitmask_full_getLsbD (Nat.le_trans hkmaLe hkcM) htLt
                          obtain ⟨_, r, hrLt, hf, hEq⟩ := hSeenSoFar t hbit
                          exact ⟨_, (mem_map_range_iff _ _ _).mpr ⟨r, hiEq ▸ hrLt, rfl⟩, hf, hEq⟩
                      refine ⟨by rw [ha1]; exact haLt, fun b hb => ?_⟩
                      rw [ha1] at hb
                      by_cases hba : b = a.toNat
                      · subst hba
                        have hraD : pws.getD (ctx.prssOff.toNat + a.toNat) 0#64 = ra :=
                          (Index64.list_getElem_eq_getD pws 0#64 hprLt (Nat.add_comm _ _)).symm
                        have hrmaD : cws.getD (ctx.drssOff.toNat + ma.toNat) 0#64 = rma :=
                          Index64.list_getD_eq_getElem cws 0#64 hdrLt
                        dsimp only [DedupP3Entry, dedupDcs]
                        rw [hraD, hkaD, hmaD, hrmaD]
                        refine ⟨hraF, hraPos, hkaLe, fun r hr => (hSubSoFar r (hiEq ▸ hr)).1,
                          hmaLt, hrmaLe, ?_⟩
                        simpa only [hkmaD] using hcsetEq.symm
                      · exact hSoFar b (lt_of_lt_succ_ne hb hba)
              · have hiLt : i.toNat < ka.toNat := Nat.lt_of_not_ge hiDone
                have hpsLt : ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat + i.toNat <
                    pws.length := pool_supp_idx_lt ctx haLt (Nat.lt_of_lt_of_le hiLt hkaLe)
                have hpsMulBd : a.toNat * ctx.kcBV.toNat ≤ ctx.npBV.toNat * ctx.kcBV.toNat :=
                  Nat.mul_le_mul_right _ (Nat.le_of_lt haLt)
                sym =>
                  fsteps_nogrp
                  · tactic => exact hFail
                  · ftactic =>
                      have hpsLt2 : i.toNat + ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat <
                          pws.length := by rw [add_rot]; exact hpsLt
                      let feat :=
                        pws[i.toNat + ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat]'hpsLt2
                      have hfeatLt : feat.toNat < ctx.pBV.toNat := by dsimp only [feat]; assumption
                      have hcidLt : feat.toNat + 12 < pws.length := by
                        rw [Nat.add_comm]; exact ctx.cid_lt hfeatLt
                      let cid := pws[feat.toNat + 12]'hcidLt
                      have hfeatD : (pws.getD (ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat +
                          i.toNat) 0#64).toNat = feat.toNat := by
                        dsimp only [feat]
                        rw [← Index64.list_getElem_eq_getD pws 0#64 hpsLt2 (add_rot _ _ _)]
                      have hcidD : compId ⟨feat.toNat, hfeatLt⟩ = cid.toNat := by
                        dsimp only [compId, cid]
                        rw [← Index64.list_getElem_eq_getD pws 0#64 hcidLt (Nat.add_comm _ _)]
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
                          · have htLt : t.toNat < kma.toNat := Nat.lt_of_not_ge htDone
                            have hdcLt : ctx.dcsetOff.toNat + ma.toNat * ctx.kcBV.toNat + t.toNat <
                                cws.length :=
                              cert_cset_idx_lt ctx hmaLt (Nat.lt_of_lt_of_le htLt hkmaLe)
                            have hdcMulBd : ma.toNat * ctx.kcBV.toNat ≤
                                ctx.mBV.toNat * ctx.kcBV.toNat :=
                              Nat.mul_le_mul_right _ (Nat.le_of_lt hmaLt)
                            sym =>
                              fsteps
                              · tactic =>
                                  have hdcLt2 : t.toNat + ctx.dcsetOff.toNat +
                                      ctx.kcBV.toNat * ma.toNat < cws.length := by
                                    rw [Nat.mul_comm, add_rot]; exact hdcLt
                                  have heq : cws[t.toNat + ctx.dcsetOff.toNat +
                                      ctx.kcBV.toNat * ma.toNat]'hdcLt2 = cid := by assumption
                                  have heqD : (cws.getD (ctx.dcsetOff.toNat +
                                      ma.toNat * ctx.kcBV.toNat + t.toNat) 0#64).toNat =
                                      cid.toNat := by
                                    rw [← Index64.list_getElem_eq_getD cws 0#64 hdcLt2
                                      (by rw [Nat.mul_comm, add_rot]), heq]
                                  refine hJsBrk _ mem ⟨rfl, fun _ => ⟨?_, ?_⟩⟩
                                  · rw [mem_map_range_iff]; exact ⟨t.toNat, htLt, heqD⟩
                                  · intro u hu
                                    have ht64 : t.toNat < 64 := Nat.lt_succ_of_lt
                                      (Nat.lt_of_lt_of_le htLt (Nat.le_trans hkmaLe hkcM))
                                    have hu' := bitmask_or_bit_getLsbD
                                      (seen := seen) (tBV := t) ht64 (i := u)
                                    rw [Nat.mod_eq_of_lt ht64] at hu
                                    change (seen ||| (1#64 <<< t)).getLsbD u = true at hu
                                    rw [hu', Bool.or_eq_true, decide_eq_true_eq] at hu
                                    rcases hu with hs | rfl
                                    · obtain ⟨huLt, r, hrLt, hf, hEq⟩ := hSeenSoFar u hs
                                      exact ⟨huLt, r, Nat.lt_succ_of_lt hrLt, hf, hEq⟩
                                    · refine ⟨htLt, i.toNat, Nat.lt_succ_self _, ?_, ?_⟩
                                      · rw [hfeatD]; exact hfeatLt
                                      · simp only [hfeatD]; rw [hcidD, heqD]
                              · tactic => exact bv_sub_step htLt
                              · tactic => rw [bv_add1_lt htLt]; exact htLt
                      rintro ⟨seen', _, found, ⟨⟩⟩ m' ⟨hm', hBrk⟩; subst m'
                      sym =>
                        fsteps
                        · tactic => exact bv_sub_step hiLt
                        · tactic =>
                            have hi1 := bv_add1_lt hiLt
                            obtain ⟨hcidMem, hSeenNew⟩ := hBrk (by assumption)
                            refine ⟨by rw [hi1]; exact hiLt, fun r hr => ?_, fun t ht => ?_⟩
                            · rw [hi1] at hr
                              by_cases hri : r = i.toNat
                              · subst hri; refine ⟨by rw [hfeatD]; exact hfeatLt, ?_⟩
                                simp only [hfeatD]; rwa [hcidD]
                              · exact hSubSoFar r (lt_of_lt_succ_ne hr hri)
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
    (hFail : Q (false, ()) mem)
    (hNext : (0 < m.toNat → ShortlexLt (dedupDcs ctx (m.toNat - 1)) (dedupDcs ctx m.toNat)) →
      J (m + (1 : BitVec 64), ()) mem) :
    wp Γ Q X (dedupLoop2M0Sub certPtr ctx.kcBV ctx.dkOff ctx.dcsetOff (J, ()) m km) mem := by
  have hclen := ctx.hcLen; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hnpM := ctx.hnpM; have hkcM := ctx.hkcM; have hmNP := ctx.hmNP
  have hBig := pow64_eq; have hclenLo := ctx.hcLenLo
  unfold ruqCertHdrWords ruqMaxPool ruqMaxK at *
  unfold dedupLoop2M0Sub
  refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
    m' = mem ∧ (0 < m.toNat → ShortlexLt (dedupDcs ctx (m.toNat - 1)) (dedupDcs ctx m.toNat))) ?_ ?_
  · intro JsM hJsM
    by_cases hm0 : m.toNat = 0
    · sym => fsteps; tactic => exact hJsM () mem ⟨rfl, fun h => absurd hm0 (Nat.ne_of_gt h)⟩
    · have hmPos : 0 < m.toNat := Nat.pos_of_ne_zero hm0
      have hmPrevLt : m.toNat - 1 < ctx.mBV.toNat :=
        Nat.lt_trans (Nat.sub_lt hmPos Nat.one_pos) hmLt
      have hdkPLt : m.toNat + ctx.dkOff.toNat - 1 < cws.length := by
        rw [add_sub1_comm hmPos]; exact ctx.dk_lt hmPrevLt
      have hmulPBd : (m.toNat - 1) * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hmPrevLt)
      have hdcMulBd : m.toNat * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hmLt)
      have hmMulMax : ctx.mBV.toNat * ctx.kcBV.toNat ≤ 4096 * 63 :=
        mul_le_prod (Nat.le_trans hmNP hnpM) hkcM
      have hmDist : (m.toNat - 1) * ctx.kcBV.toNat =
          m.toNat * ctx.kcBV.toNat - ctx.kcBV.toNat := by rw [Nat.sub_mul, Nat.one_mul]
      have hkcGe : ctx.kcBV.toNat ≤ m.toNat * ctx.kcBV.toNat :=
        Nat.le_mul_of_pos_left _ hmPos
      sym =>
        fsteps_nogrp
        ftactic =>
            let kp := cws[m.toNat + ctx.dkOff.toNat - 1]'hdkPLt
            have hkpLe : kp.toNat ≤ km.toNat := by dsimp only [kp]; assumption
            have hkpD : (cws.getD (ctx.dkOff.toNat + (m.toNat - 1)) 0#64).toNat = kp.toNat := by
              dsimp only [kp]
              rw [← Index64.list_getElem_eq_getD cws 0#64 hdkPLt (add_sub1_comm hmPos)]
            refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
              m' = mem ∧ ShortlexLt (dedupDcs ctx (m.toNat - 1)) (dedupDcs ctx m.toNat)) ?_ ?_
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
                        · have hsLt : s.toNat < km.toNat := Nat.lt_of_not_ge hsDone
                          have hsKc : s.toNat < ctx.kcBV.toNat := Nat.lt_of_lt_of_le hsLt hkmLe
                          have hcpLt := cert_cset_idx_lt ctx hmPrevLt hsKc
                          have hcmLt := cert_cset_idx_lt ctx hmLt hsKc
                          have hcpIdx := ctx.dcset_prev_toNat hmPos hmPrevLt hsKc
                          have hcpIdxLt :
                              (ctx.dcsetOff + (m - (1 : BitVec 64)) * ctx.kcBV + s).toNat <
                              cws.length := hcpIdx ▸ hcpLt
                          sym =>
                            fsteps
                            · tactic =>
                                refine hJsBrk _ mem ⟨rfl, fun hlt => ?_⟩
                                have hltN := of_decide_eq_true hlt
                                rw [Index64.list_getElem_eq_getD cws 0#64 _ (add_sub_mul_rot hmPos),
                                  Index64.list_getElem_eq_getD cws 0#64 _ (add_rot _ _ _)] at hltN
                                exact ⟨hsLt, hEqSoFar, hltN⟩
                            · tactic => exact bv_sub_step hsLt
                            · tactic =>
                                have hs1 := bv_add1_lt hsLt
                                have hcmLt2 : s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat < cws.length := by
                                  rw [add_rot]; exact hcmLt
                                have hcpLt3 : s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - ctx.kcBV.toNat < cws.length := by
                                  rw [add_sub_mul_rot hmPos]; exact hcpLt
                                have hEqS : cws[s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - ctx.kcBV.toNat]'hcpLt3 =
                                  cws[s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat]'hcmLt2 := by assumption
                                refine ⟨by rw [hs1]; exact hsLt, fun u hu => ?_⟩
                                rw [hs1] at hu
                                by_cases hus : u = s.toNat
                                · subst hus
                                  rw [← Index64.list_getElem_eq_getD cws 0#64 hcpLt3
                                      (add_sub_mul_rot hmPos),
                                    ← Index64.list_getElem_eq_getD cws 0#64 hcmLt2 (add_rot _ _ _),
                                    hEqS]
                                · exact hEqSoFar u (lt_of_lt_succ_ne hu hus)
                    rintro ⟨s, lt, ⟨⟩⟩ m' ⟨hm', hBrk⟩; subst m'
                    sym =>
                      fsteps
                      · tactic =>
                          obtain ⟨hsLt, hEqPre, hLtS⟩ := hBrk (by assumption)
                          refine hJsEq () mem ⟨rfl, Or.inr ⟨?_, s.toNat, ?_, ?_, ?_⟩⟩
                          · dsimp only [dedupDcs]
                            rw [List.length_map, List.length_map, List.length_range,
                              List.length_range, hkpD, hkmD, hkpEqN]
                          · dsimp only [dedupDcs]
                            rw [List.length_map, List.length_range, hkpD, hkpEqN]; exact hsLt
                          · intro u hu; dsimp only [dedupDcs]; rw [hkpD, hkmD,
                              map_range_getD _ _ u (hkpEqN ▸ Nat.lt_trans hu hsLt),
                              map_range_getD _ _ u (Nat.lt_trans hu hsLt)]
                            exact hEqPre u hu
                          · dsimp only [dedupDcs]
                            rw [hkpD, hkmD, map_range_getD _ _ s.toNat (hkpEqN ▸ hsLt),
                              map_range_getD _ _ s.toNat hsLt]
                            exact hLtS
                · tactic =>
                    have hkpLt : kp.toNat < km.toNat := by
                      have hne : kp ≠ km := by assumption
                      exact Nat.lt_of_le_of_ne hkpLe fun he => hne (BitVec.eq_of_toNat_eq he)
                    refine hJsEq () mem ⟨rfl, Or.inl ?_⟩
                    dsimp only [dedupDcs]
                    rw [List.length_map, List.length_map, List.length_range, List.length_range,
                      hkpD, hkmD]
                    exact hkpLt
            rintro ⟨⟩ m' ⟨hm', hSL⟩; subst m'
            exact hJsM () mem ⟨rfl, fun _ => hSL⟩
  rintro ⟨⟩ m' ⟨hm', hSLM⟩; subst m'
  sym => fsteps; tactic => exact hSLM

private theorem dedup_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr : BitVec 64} {pws cws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : DedupCtx pws cws) (hm : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem)
    (hP1 : DedupP1 ctx)
    (hPost : ∀ ok : Bool, (ok = true → DedupValid pws cws) → Q (ok, ()) mem) :
    wp Γ Q X (dedupLoop2Sub poolPtr certPtr ctx.pBV ctx.ncBV ctx.npBV ctx.kcBV ctx.mBV
      ctx.prssOff ctx.pkOff ctx.psuppOff ctx.repOff ctx.drssOff ctx.dkOff ctx.dcsetOff) mem := by
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  have hplen := ctx.hpLen; have hclen := ctx.hcLen
  have hprss := ctx.hprss; have hpk := ctx.hpk; have hpsupp := ctx.hpsupp
  have hrep := ctx.hrep; have hdrss := ctx.hdrss; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hpM := ctx.hpM; have hncM := ctx.hncM; have hnpM := ctx.hnpM
  have hkcM := ctx.hkcM; have hmNP := ctx.hmNP
  have hBig := pow64_eq; have hclenLo := ctx.hcLenLo
  unfold ruqPoolHdrWords ruqCertHdrWords ruqMaxComps ruqMaxPool ruqMaxK at *
  unfold dedupLoop2Sub
  refine wp_loop_inv_same (ts := [i64])
    (fun (m, ()) => m.toNat ≤ ctx.mBV.toNat ∧
      (∀ k < m.toNat, DedupP2Entry ctx k) ∧
      (∀ k : Nat, k + 1 < m.toNat → ShortlexLt (dedupDcs ctx k) (dedupDcs ctx (k + 1))))
    (fun (m, ()) => ctx.mBV.toNat - m.toNat)
    (fun J hJ => ?_) (fun J (m, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h, fun _ h => by simp at h⟩
  · rcases hinv with ⟨hmLe, hSoFar, hSLSoFar⟩
    by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
    · have hmEqN : m.toNat = ctx.mBV.toNat := Nat.le_antisymm hmLe hmDone
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [hmEqN] at hSoFar hSLSoFar
          exact dedup_loop3_wp ctx hm hP1 hSoFar hSLSoFar hPost
    · have hmLt : m.toNat < ctx.mBV.toNat := Nat.lt_of_not_ge hmDone
      have hdrLt : m.toNat + ctx.drssOff.toNat < cws.length := by
        rw [Nat.add_comm]; exact ctx.drss_lt hmLt
      have hdkLt : m.toNat + ctx.dkOff.toNat < cws.length := by
        rw [Nat.add_comm]; exact ctx.dk_lt hmLt
      sym =>
        fsteps_nogrp
        · tactic => exact hFail
        · ftactic =>
            let rm := cws[m.toNat + ctx.drssOff.toNat]'hdrLt
            let km := cws[m.toNat + ctx.dkOff.toNat]'hdkLt
            have hrmF : f64IsFinite rm = true := (f64IsFinite_iff_expMask rm).mpr (by assumption)
            have hrmPos : 0 < f64ValRat rm := (fcmpLeaf_gt_zero_iff hrmF).mp (by assumption)
            have hkmLe : km.toNat ≤ ctx.kcBV.toNat := by
              dsimp only [km]; exact Nat.le_of_not_lt (by assumption)
            have hkmD : (cws.getD (ctx.dkOff.toNat + m.toNat) 0#64).toNat = km.toNat := by
              dsimp only [km]
              rw [← Index64.list_getElem_eq_getD cws 0#64 hdkLt (Nat.add_comm _ _)]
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
              · have htEq : t.toNat = km.toNat := Nat.le_antisymm htLe htDone
                have hsortM : StrictlySorted (dedupDcs ctx m.toNat) := by
                  apply strictlySorted_of_adj_lt; intro u hu
                  dsimp only [dedupDcs] at hu ⊢
                  rw [List.length_map, List.length_range, hkmD] at hu
                  rw [hkmD, map_range_getD _ _ u (Nat.lt_of_succ_lt hu),
                    map_range_getD _ _ (u + 1) hu]
                  exact hAdjT u (htEq ▸ hu)
                have hbndM : ∀ c ∈ dedupDcs ctx m.toNat, c < ctx.ncBV.toNat := by
                  intro c hc; dsimp only [dedupDcs] at hc; rw [hkmD, mem_map_range_iff] at hc
                  obtain ⟨u, hu, rfl⟩ := hc; exact hBndT u (htEq ▸ hu)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine dedup_loop2_m0_wp ctx hm hmLt hkmLe hkmD hFail fun hSLM => ?_
                    have hm1 := bv_add1_lt hmLt
                    refine ih (m + (1 : BitVec 64), ()) (bv_sub_step hmLt) ?_
                    have hrmD : cws.getD (ctx.drssOff.toNat + m.toNat) 0#64 = rm :=
                      (Index64.list_getElem_eq_getD cws 0#64 hdrLt (Nat.add_comm _ _)).symm
                    dsimp only
                    refine ⟨by rw [hm1]; exact hmLt, fun k hk => ?_, fun k hk => ?_⟩
                    · rw [hm1] at hk
                      by_cases hkm : k = m.toNat
                      · subst hkm; dsimp only [DedupP2Entry]; rw [hrmD]
                        exact ⟨hrmF, hrmPos, hkmD.symm ▸ hkmLe, hsortM, hbndM⟩
                      · exact hSoFar k (lt_of_lt_succ_ne hk hkm)
                    · rw [hm1] at hk
                      by_cases hkm : k + 1 = m.toNat
                      · have h := hSLM (hkm ▸ Nat.succ_pos k); rwa [← hkm] at h
                      · exact hSLSoFar k (lt_of_lt_succ_ne hk hkm)
              · have htLt : t.toNat < km.toNat := Nat.lt_of_not_ge htDone
                have hdcLt : ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t.toNat <
                    cws.length := cert_cset_idx_lt ctx hmLt (Nat.lt_of_lt_of_le htLt hkmLe)
                sym =>
                  fsteps_nogrp
                  · tactic => exact hFail
                  · ftactic =>
                      have hdcLt2 : t.toNat + ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat <
                          cws.length := by rw [add_rot]; exact hdcLt
                      have hcLt : (cws[t.toNat + ctx.dcsetOff.toNat +
                          m.toNat * ctx.kcBV.toNat]'hdcLt2).toNat < ctx.ncBV.toNat := by assumption
                      refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
                        m' = mem ∧ (0 < t.toNat →
                          (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                            (t.toNat - 1)) 0#64).toNat <
                          (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                            t.toNat) 0#64).toNat)) ?_ ?_
                      · intro JsPrev hJsPrev
                        by_cases ht0 : t.toNat = 0
                        · sym => fsteps; tactic =>
                            exact hJsPrev () mem ⟨rfl, fun h => absurd ht0 (Nat.ne_of_gt h)⟩
                        · have htPos : 0 < t.toNat := Nat.pos_of_ne_zero ht0
                          have hprLt : ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                              (t.toNat - 1) < cws.length :=
                            cert_cset_idx_lt ctx hmLt
                              (Nat.lt_of_lt_of_le
                                (Nat.lt_trans (Nat.sub_lt htPos Nat.one_pos) htLt) hkmLe)
                          sym =>
                            fsteps
                            · tactic =>
                                have hprLt2 : t.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - 1 < cws.length := by
                                  rw [add_rot, Nat.add_sub_assoc htPos]; exact hprLt
                                have hlt : (cws[t.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - 1]'hprLt2).toNat <
                                  (cws[t.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat]'hdcLt2).toNat := by assumption
                                refine hJsPrev () mem ⟨rfl, fun _ => ?_⟩
                                rwa [← Index64.list_getElem_eq_getD cws 0#64 hprLt2
                                    (by rw [add_rot, Nat.add_sub_assoc htPos]),
                                  ← Index64.list_getElem_eq_getD cws 0#64 hdcLt2 (add_rot _ _ _)]
                            · tactic => exact hFail
                      rintro ⟨⟩ m' ⟨hm', hPrevLt⟩; subst m'
                      sym =>
                        fsteps
                        · tactic => exact bv_sub_step htLt
                        · tactic =>
                            have ht1 := bv_add1_lt htLt
                            refine ⟨by rw [ht1]; exact htLt, fun u hu => ?_, fun u hu => ?_⟩
                            · rw [ht1] at hu
                              by_cases hut : u = t.toNat
                              · subst hut
                                rwa [← Index64.list_getElem_eq_getD cws 0#64 hdcLt2 (add_rot _ _ _)]
                              · exact hBndT u (lt_of_lt_succ_ne hu hut)
                            · rw [ht1] at hu
                              by_cases hut : u + 1 = t.toNat
                              · have h := hPrevLt (hut ▸ Nat.succ_pos u); rwa [← hut] at h
                              · exact hAdjT u (lt_of_lt_succ_ne hu hut)
        · tactic => exact hFail
        · tactic => exact hFail

/-! ## 6. Top-Level WP Theorem (`ruq_check_dedup_wp`, `<= std3`) -/

/-- `ruq_check_dedup` satisfies `ruqCheckDedupSpec` (`<= std3`, `0` sorry, `0` maxHeartbeats). -/
public theorem ruq_check_dedup_wp (Γ : Env) :
    ∀ xs m Q X, ruqCheckDedupSpec xs m Q X → Func.wp Γ ruq_check_dedup_body xs m Q X := by
  rintro ⟨poolPtr, certPtr, ⟨⟩⟩ mem Q X ⟨pws, cws, R, hMem, hPoolHdr, hCertHdr, hPost⟩
  have hMemR : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem := fperm% hMem
  clear hMem
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  rcases hPoolHdr with ⟨hp12, _, _, _, _, hp1, hpM, hnc1, hncM, hnp1, hnpM, hkcM, _, _, _, _, _,
    _, _, _, _, hpsz⟩
  rcases hCertHdr with ⟨hc8, _, _, hm1, hmNP, _, _, _, _, _, _, hcsz⟩
  have hpLen : pws.length =
      ruqPoolHdrWords + (pws.getD 3 0#64).toNat +
        (pws.getD 5 0#64).toNat * (2 + (pws.getD 6 0#64).toNat) :=
    Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) hpsz
  have hcLen : cws.length =
      ruqCertHdrWords + (pws.getD 5 0#64).toNat +
        (cws.getD 2 0#64).toNat * (3 + (pws.getD 6 0#64).toNat) :=
    Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) hcsz
  have hp12' : 12 ≤ pws.length := hp12
  have hc8' : 8 ≤ cws.length := hc8
  have hBig := pow64_eq
  dsimp only [Func.wp, ruq_check_dedup_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      let pBV := pws[3]'(Nat.lt_of_lt_of_le (by decide) hp12)
      let ncBV := pws[4]'(Nat.lt_of_lt_of_le (by decide) hp12)
      let npBV := pws[5]'(Nat.lt_of_lt_of_le (by decide) hp12)
      let kcBV := pws[6]'(Nat.lt_of_lt_of_le (by decide) hp12)
      let mBV := cws[2]'(Nat.lt_of_lt_of_le (by decide) hc8)
      have hpEq : pBV = pws.getD 3 0#64 := (Index64.list_getD_eq_getElem pws 0#64 _).symm
      have hncEq : ncBV = pws.getD 4 0#64 := (Index64.list_getD_eq_getElem pws 0#64 _).symm
      have hnpEq : npBV = pws.getD 5 0#64 := (Index64.list_getD_eq_getElem pws 0#64 _).symm
      have hkcEq : kcBV = pws.getD 6 0#64 := (Index64.list_getD_eq_getElem pws 0#64 _).symm
      have hmEq : mBV = cws.getD 2 0#64 := (Index64.list_getD_eq_getElem cws 0#64 _).symm
      have hp1' : 1 ≤ pBV.toNat := hpEq.symm ▸ hp1
      have hpM' : pBV.toNat ≤ ruqMaxComps := hpEq.symm ▸ hpM
      have hnc1' : 1 ≤ ncBV.toNat := hncEq.symm ▸ hnc1
      have hncM' : ncBV.toNat ≤ ruqMaxComps := hncEq.symm ▸ hncM
      have hnp1' : 1 ≤ npBV.toNat := hnpEq.symm ▸ hnp1
      have hnpM' : npBV.toNat ≤ ruqMaxPool := hnpEq.symm ▸ hnpM
      have hkcM' : kcBV.toNat ≤ ruqMaxK := hkcEq.symm ▸ hkcM
      have hm1' : 1 ≤ mBV.toNat := hmEq.symm ▸ hm1
      have hmNP' : mBV.toNat ≤ npBV.toNat := hmEq.symm ▸ hnpEq.symm ▸ hmNP
      have hmM' : mBV.toNat ≤ ruqMaxPool := Nat.le_trans hmNP' hnpM'
      have h12 : (12 : BitVec 64).toNat = 12 := rfl; have h8 : (8 : BitVec 64).toNat = 8 := rfl
      have hprss : ((12 : BitVec 64) + pBV).toNat = ruqPoolHdrWords + pBV.toNat :=
        (bv_add_chain (a := 12) (b := pBV) rfl (Nat.le_refl _) hpM' (by decide)).1
      have hpk : ((12 : BitVec 64) + pBV + npBV).toNat =
          ruqPoolHdrWords + pBV.toNat + npBV.toNat :=
        (bv_add_chain hprss (hprss.symm ▸ Nat.add_le_add_left hpM' _) hnpM' (by decide)).1
      have hpsupp : ((12 : BitVec 64) + pBV + npBV + npBV).toNat =
          ruqPoolHdrWords + pBV.toNat + npBV.toNat + npBV.toNat :=
        (bv_add_chain hpk (hpk.symm ▸ Nat.add_le_add (Nat.add_le_add_left hpM' _) hnpM')
          hnpM' (by decide)).1
      have hrep : ((8 : BitVec 64) + npBV).toNat = ruqCertHdrWords + npBV.toNat :=
        (bv_add_chain (a := 8) (b := npBV) rfl (Nat.le_refl _) hnpM' (by decide)).1
      have hdrss : ((8 : BitVec 64) + npBV + mBV).toNat =
          ruqCertHdrWords + npBV.toNat + mBV.toNat :=
        (bv_add_chain hrep (hrep.symm ▸ Nat.add_le_add_left hnpM' _) hmM' (by decide)).1
      have hdk : ((8 : BitVec 64) + npBV + mBV + mBV).toNat =
          ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat :=
        (bv_add_chain hdrss (hdrss.symm ▸ Nat.add_le_add (Nat.add_le_add_left hnpM' _) hmM')
          hmM' (by decide)).1
      have hdcset : ((8 : BitVec 64) + npBV + mBV + mBV + mBV).toNat =
          ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat + mBV.toNat :=
        (bv_add_chain hdk
          (hdk.symm ▸ Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hnpM' _) hmM') hmM')
          hmM' (by decide)).1
      let ctx : DedupCtx pws cws :=
        ⟨pBV, ncBV, npBV, kcBV, mBV,
          12 + pBV, 12 + pBV + npBV, 12 + pBV + npBV + npBV,
          8 + npBV, 8 + npBV + mBV, 8 + npBV + mBV + mBV, 8 + npBV + mBV + mBV + mBV,
          hpEq, hncEq, hnpEq, hkcEq, hmEq, hprss, hpk, hpsupp, hrep, hdrss, hdk, hdcset,
          hpEq.symm ▸ hnpEq.symm ▸ hkcEq.symm ▸ hpLen,
          hnpEq.symm ▸ hmEq.symm ▸ hkcEq.symm ▸ hcLen,
          hp1', hpM', hnc1', hncM', hnp1', hnpM', hkcM', hm1', hmNP'⟩
      have hpLenCid : 12 + pBV.toNat ≤ pws.length :=
        Nat.le_trans (Nat.le_add_right _ _) ctx.hpLenLo
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ pBV.toNat ∧
          ∀ k < j.toNat, (pws.getD (ruqPoolHdrWords + k) 0#64).toNat < ncBV.toNat)
        (fun (j, ()) => pBV.toNat - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases hinv1 with ⟨hjLe, hCidSoFar⟩
        by_cases hjDone : pBV.toNat ≤ j.toNat
        · have hjEq : j.toNat = pBV.toNat := Nat.le_antisymm hjLe hjDone
          sym =>
            fsteps_nogrp
            ftactic =>
              have hP1 : ∀ k : Fin pBV.toNat,
                  (pws.getD (ruqPoolHdrWords + k.val) 0#64).toNat < ncBV.toNat :=
                fun k => hCidSoFar k.val (hjEq.symm ▸ k.isLt)
              exact dedup_loop2_wp ctx hMemR hP1 hPost
        · have hjLt : j.toNat < pBV.toNat := Nat.lt_of_not_ge hjDone
          sym =>
            fsteps
            · tactic => exact hFail
            · tactic => exact bv_sub_step hjLt
            · tactic =>
                have hj1 := bv_add1_lt hjLt
                refine ⟨by rw [hj1]; exact hjLt, fun k hk => ?_⟩
                rw [hj1] at hk
                by_cases hkj : k = j.toNat
                · subst hkj
                  have hcidLt : j.toNat + 12 < pws.length := by
                    rw [Nat.add_comm]; exact ctx.cid_lt hjLt
                  have hlt : (pws[j.toNat + 12]'hcidLt).toNat < ncBV.toNat := by
                    dsimp only [ncBV]; assumption
                  unfold ruqPoolHdrWords
                  rwa [← Index64.list_getElem_eq_getD pws 0#64 hcidLt (Nat.add_comm _ _)]
                · exact hCidSoFar k (lt_of_lt_succ_ne hk hkj)

#assert_std3 ruq_check_dedup_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Dedup
