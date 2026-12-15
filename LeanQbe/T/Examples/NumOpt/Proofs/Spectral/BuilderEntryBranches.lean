/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Spectral.BuilderEntryBranches`: Sliced WP Lemmas for `bwen_spectral_build_banded_L`

Private helper module for `BuilderEntry.lean` containing `c0_subexpr!` anchors, scratch-partition
framing, and per-mode WP lemmas (`IDENTITY`, `AR8`, `AR8_MS`, `MS_012`/`MS1_012`, `PRES_SCALE`,
post-mode Cholesky & SPC1 header emission) keeping every declaration compact and well under default
heartbeats (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntryBranches

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
open LeanQbe.T.Examples.NumOpt.Proofs.Tactics LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. BitVec & Array Framing Helpers -/

public theorem bv64_add_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
public theorem bv64_sub_small {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
public theorem bv64_mul_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
private theorem mod64_of_le {x bd : Nat} (hx : x ≤ bd) (hb : bd < 2 ^ 64) : x % 2 ^ 64 = x :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hb)
private theorem bv_inc_n {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 1048576) :
    (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt hn (by decide)))
private theorem dec_sub {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : n - (t + 1).toNat < n - t.toNat :=
  h1 ▸ Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)
private theorem inc_le {t : BitVec 64} {n : Nat}
    (h1 : (t + 1).toNat = t.toNat + 1) (ht : t.toNat < n) : (t + 1).toNat ≤ n := h1 ▸ ht
private theorem dec_sub_n {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 1048576) :
    n - (t + 1).toNat < n - t.toNat := dec_sub (bv_inc_n ht hn) ht
private theorem inc_le_n {t : BitVec 64} {n : Nat} (ht : t.toNat < n) (hn : n ≤ 1048576) :
    (t + 1).toNat ≤ n := inc_le (bv_inc_n ht hn) ht
private theorem len_drop_take {α : Type} {xs : List α} {a b : Nat} (h : a + b ≤ xs.length) :
    ((xs.drop a).take b).length = b := by
  rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' h)]
private theorem add_k_mul (a b k : Nat) : a + k * b + b = a + (k + 1) * b := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
private theorem add_km_mul (a b k m : Nat) : a + k * b + m * b = a + (k + m) * b := by
  rw [Nat.add_assoc, ← Nat.add_mul]
private theorem ite_sub_add_ge {j0 i m : Nat} (h : j0 = if m < i then i - m else 0) :
    i ≤ j0 + m := by
  by_cases hlt : m < i
  · rw [ite_eq_left hlt] at h; rw [h, Nat.sub_add_cancel (Nat.le_of_lt hlt)]; exact Nat.le_refl _
  · rw [ite_eq_right hlt] at h; rw [h, Nat.zero_add]; exact Nat.le_of_not_lt hlt
private theorem ite_sub_le_min {j0 j1 i m n : Nat}
    (h0 : j0 = if m < i then i - m else 0) (h1 : j1 = min n (i + m + 1)) (hi : i < n) :
    j0 ≤ j1 := by
  have hj0 : j0 ≤ i := by
    by_cases h : m < i
    · rw [ite_eq_left h] at h0; exact h0 ▸ Nat.sub_le i m
    · rw [ite_eq_right h] at h0; exact h0 ▸ Nat.zero_le _
  exact h1 ▸ Nat.le_min.mpr ⟨Nat.le_trans hj0 (Nat.le_of_lt hi),
    Nat.le_trans hj0 (Nat.le_trans (Nat.le_add_right i m) (Nat.le_succ _))⟩
private theorem bv_add_add1 {a b : BitVec 64} (ha : a.toNat ≤ 1048576) (hb : b.toNat ≤ 64) :
    (a + b + 1).toNat = a.toNat + b.toNat + 1 := by
  have hab : a.toNat + b.toNat ≤ 1048576 + 64 := Nat.add_le_add ha hb
  have h1a := bv64_add_small (a := a) (b := b) (Nat.lt_of_le_of_lt hab (by decide))
  rw [bv64_add1_toNat _ (h1a.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hab 1) (by decide)),
    h1a]
private theorem band_off_bv {kk m i : BitVec 64} (hlo : i.toNat ≤ kk.toNat + m.toNat)
    (hkk : kk.toNat ≤ 1048576) (hm : m.toNat ≤ 64) :
    (kk + m - i).toNat = kk.toNat + m.toNat - i.toNat := by
  have ha := bv64_add_small (a := kk) (b := m)
    (Nat.lt_of_le_of_lt (Nat.add_le_add hkk hm) (by decide))
  rw [bv64_sub_small (ha.symm ▸ hlo), ha]
private theorem band_off_lt {kk m i : Nat} (hlo : i ≤ kk + m) (hhi : kk < i + m + 1) :
    kk + m - i < 2 * m + 1 := by
  refine Nat.sub_lt_left_of_lt_add hlo ?_
  have h1 := Nat.add_lt_add_right hhi m
  rw [Nat.add_assoc i m 1, Nat.add_assoc i (m + 1) m, Nat.add_assoc m 1 m, Nat.add_comm 1 m,
    ← Nat.add_assoc m m 1, ← Nat.two_mul] at h1
  exact h1
private theorem ar8_ms_kk_bds {nBV i kk k1 muBV filtMBV : BitVec 64} {sL f0L hL : Nat}
    (hnMax : nBV.toNat ≤ 1048576) (hmuLe : muBV.toNat ≤ 16) (hfm24 : filtMBV.toNat ≤ 24)
    (hmuLeFm : muBV.toNat ≤ filtMBV.toNat) (hsigL : sL = nBV.toNat)
    (hf0L : f0L = 2 * muBV.toNat + 1) (hhL : hL = 2 * filtMBV.toNat + 1)
    (hk1N : k1.toNat ≤ nBV.toNat) (hk1IM : k1.toNat ≤ i.toNat + muBV.toNat + 1)
    (hkkMuLo : i.toNat ≤ kk.toNat + muBV.toNat) (hkkLt : kk.toNat < k1.toNat) :
    kk.toNat < sL ∧ (kk + 1).toNat = kk.toNat + 1 ∧
    (kk + muBV - i).toNat = kk.toNat + muBV.toNat - i.toNat ∧ (kk + muBV - i).toNat < f0L ∧
    (kk + filtMBV - i).toNat = kk.toNat + filtMBV.toNat - i.toNat ∧
    (kk + filtMBV - i).toNat < hL := by
  have hkkN := Nat.lt_of_lt_of_le hkkLt hk1N; have hkkMax := Nat.le_trans (Nat.le_of_lt hkkN) hnMax
  have hkkMu := band_off_bv hkkMuLo hkkMax (Nat.le_trans hmuLe (by decide))
  have hkkFmLo := Nat.le_trans hkkMuLo (Nat.add_le_add_left hmuLeFm _)
  have hkkFm := band_off_bv hkkFmLo hkkMax (Nat.le_trans hfm24 (by decide))
  exact ⟨hsigL.symm ▸ hkkN, bv_inc_n hkkLt (Nat.le_trans hk1N hnMax), hkkMu,
    hkkMu.symm ▸ hf0L.symm ▸ band_off_lt hkkMuLo (Nat.lt_of_lt_of_le hkkLt hk1IM), hkkFm,
    hkkFm.symm ▸ hhL.symm ▸ band_off_lt hkkFmLo (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le hkkLt hk1IM) (Nat.add_le_add_right (Nat.add_le_add_left hmuLeFm _) 1))⟩
private theorem bv_add1_lt_of_le {x : BitVec 64} {b : Nat} (hx : x.toNat ≤ b) (hb : b ≤ 64) :
    (x + 1).toNat = x.toNat + 1 :=
  bv_inc_n (Nat.lt_succ_of_le hx) (Nat.le_trans (Nat.add_le_add_right hb 1) (by decide))

public theorem bv64_two_mul_add1 {x : BitVec 64} (hx : x.toNat ≤ 64) :
    ((2 : BitVec 64) * x + (1 : BitVec 64)).toNat = 2 * x.toNat + 1 := by
  have h2m : 2 * x.toNat ≤ 128 := Nat.mul_le_mul_left 2 hx
  have hm := bv64_mul_small (a := (2 : BitVec 64)) (b := x) (Nat.lt_of_le_of_lt h2m (by decide))
  rw [bv64_add_small (hm.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right h2m 1) (by decide)), hm]
  rfl
public theorem bv64_mul8_eq (k : BitVec 64) {n : Nat} (hk : k.toNat = n) :
    k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hk, BitVec.toNat_ofNat,
    show ((8 : BitVec 64)).toNat = 8 from rfl, Nat.mul_comm]
public theorem bv64_ptr_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]
public theorem bv64_ptr_mul8_step {base p : BitVec 64} {a b : Nat}
    (hp : p = base + BitVec.ofNat 64 (8 * a)) (k : BitVec 64) (hk : k.toNat = b) :
    p + k * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [hp, bv64_mul8_eq k hk, bv64_ptr_add, Nat.mul_add]
public theorem array64_slice_split (base : BitVec 64) (xs : List (BitVec 64))
    (off len : Nat) (h : off + len ≤ xs.length) :
    array64 base xs = (array64 base (xs.take off) ⋆
      array64 (base + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))) := by
  rw [array64_split_at base xs off (le_of_add_le_left h),
    array64_split_add base (xs.drop off) off len
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h),
    List.drop_drop, sep_assoc]
public theorem array64_slice_join (base : BitVec 64) {off len : Nat}
    (l0 l1 l2 : List (BitVec 64)) (h0 : l0.length = off) (h1 : l1.length = len) :
    (array64 base l0 ⋆ array64 (base + BitVec.ofNat 64 (8 * off)) l1 ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + len))) l2) =
      array64 base (l0 ++ l1 ++ l2) := by
  rw [array64_append, array64_append]; simp only [List.length_append, h0, h1, sep_assoc]

public theorem stride_col_lt {p ns st c : Nat} (hns : 1 ≤ ns) (hnsLe : ns ≤ p)
    (hst : st = if ns < p then p / ns else 1) (hc : c < ns) : c * st < p := by
  by_cases hlt : ns < p
  · rw [ite_eq_left hlt] at hst
    have hst1 : 1 ≤ st := hst.symm ▸ Nat.div_pos (Nat.le_of_lt hlt) hns
    have hmul : c * st + st ≤ ns * st := Nat.succ_mul c st ▸ Nat.mul_le_mul_right st hc
    have hdiv : ns * st ≤ p := hst.symm ▸ Nat.mul_div_le p ns
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hst1 _) (Nat.le_trans hmul hdiv)
  · rw [ite_eq_right hlt] at hst; rw [hst, Nat.mul_one]; exact Nat.lt_of_lt_of_le hc hnsLe

public theorem array64_row_focus {base : BitVec 64} {xs : List (BitVec 64)}
    {iBV wBV : BitVec 64} {n w : Nat}
    (hi : iBV.toNat < n) (hw : wBV.toNat = w) (hmu : iBV.toNat * w < 2 ^ 64)
    (hL : n * w ≤ xs.length) :
    ∃ (rowWs : List (BitVec 64)) (F : Mem 64 → Prop), rowWs.length = w ∧
      array64 base xs = (array64 (base + iBV * wBV * 8) rowWs ⋆ F) ∧
      (∀ rowWs' : List (BitVec 64), rowWs'.length = w →
        ∃ xs' : List (BitVec 64), xs'.length = xs.length ∧
          (array64 (base + iBV * wBV * 8) rowWs' ⋆ F) = array64 base xs') := by
  have hmul : (iBV * wBV).toNat = iBV.toNat * w := by
    rw [bv64_mul_small (by rw [hw]; exact hmu), hw]
  have hbd : iBV.toNat * w + w ≤ xs.length :=
    Nat.le_trans (Nat.succ_mul iBV.toNat w ▸ Nat.mul_le_mul_right w hi) hL
  have hptr : base + BitVec.ofNat 64 (8 * (iBV.toNat * w)) = base + iBV * wBV * 8 := by
    rw [bv64_mul8_eq _ hmul]
  let off := iBV.toNat * w
  refine ⟨(xs.drop off).take w, array64 base (xs.take off) ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + w))) (xs.drop (off + w)),
    len_drop_take hbd, ?_, ?_⟩
  · rw [array64_slice_split base xs off w hbd, hptr]; fperm
  · intro rowWs' hrL
    have htk : (xs.take off).length = off := List.length_take_of_le (le_of_add_le_left hbd)
    refine ⟨xs.take off ++ rowWs' ++ xs.drop (off + w), by
      rw [List.length_append, List.length_append, htk, hrL, List.length_drop]
      exact Nat.add_sub_of_le hbd, ?_⟩
    have hJ := array64_slice_join base (off := off) (len := w) (xs.take off) rowWs'
      (xs.drop (off + w)) htk hrL
    rw [hptr] at hJ; rw [← hJ]; fperm

public theorem array64_col_focus {base : BitVec 64} {xs : List (BitVec 64)}
    {cBV stBV nBV : BitVec 64} {p n : Nat}
    (hc : cBV.toNat * stBV.toNat < p) (hn : nBV.toNat = n)
    (hpM : p ≤ bwenMaxDim) (hnM : n ≤ bwenMaxDim) (hL : n * p ≤ xs.length) :
    ∃ (colWs : List (BitVec 64)) (F : Mem 64 → Prop),
      colWs.length = n ∧ array64 base xs = (array64 (base + cBV * stBV * nBV * 8) colWs ⋆ F) := by
  unfold bwenMaxDim at hpM hnM
  have h1 : (cBV * stBV).toNat = cBV.toNat * stBV.toNat :=
    bv64_mul_small (Nat.lt_of_lt_of_le hc (Nat.le_trans hpM (by decide)))
  have hnp : p * n ≤ 1048576 * 1048576 := Nat.mul_le_mul hpM hnM
  have h2 : cBV.toNat * stBV.toNat * n ≤ p * n := Nat.mul_le_mul_right n (Nat.le_of_lt hc)
  have hL' : p * n ≤ xs.length := Nat.mul_comm n p ▸ hL
  obtain ⟨colWs, F, hlen, hsp, _⟩ :=
    array64_row_focus (base := base) (xs := xs) (iBV := cBV * stBV) (wBV := nBV) (n := p) (w := n)
      (h1.symm ▸ hc) hn (h1.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans h2 hnp) (by decide)) hL'
  exact ⟨colWs, F, hlen, hsp⟩

public structure BuildCalleeEnv (Γ : Env) : Prop where
  hCondSz : Γ.Has "bwen_sc_cond_bytes_size" bwenScCondBytesSizeSpec
  hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec
  hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec
  hSmooth : Γ.Has "bwen_sc_ms_smooth_kernel" bwenScMsSmoothKernelSpec
  hDeriv : Γ.Has "bwen_sc_ms_deriv_kernels" bwenScMsDerivKernelsSpec
  hExtrap : Γ.Has "bwen_sc_build_edge_extrap" bwenScBuildEdgeExtrapSpec
  hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec
  hCVar : Γ.Has "bwen_sc_colored_var_banded" bwenScColoredVarBandedSpec
  hAR : Γ.Has "bwen_sc_ar_levinson_durbin" bwenScArLevinsonDurbinSpec
  hCap : Γ.Has "bwen_sc_cap_sigma_and_spikes" bwenScCapSigmaAndSpikesSpec
  hChol : Γ.Has "bwen_sc_form_normal_and_chol" bwenScFormNormalAndCholSpec
  hSharp : Γ.Has "bwen_sc_sharp_and_psd" bwenScSharpAndPsdSpec
  hDark : Γ.Has "bwen_sc_dark_cov" bwenScDarkCovSpec

/-! ## 2. `BuildCtx`, `BuildState`, & 15-Region Scratch Partition -/

public structure BuildCtx where
  probPtr : BitVec 64
  cfgPtr : BitVec 64
  spc1Ptr : BitVec 64
  spc1LenPtr : BitVec 64
  scrPtr : BitVec 64
  nBV : BitVec 64
  pBV : BitVec 64
  mflags : BitVec 64
  mBV : BitVec 64
  degBV : BitVec 64
  arQBV : BitVec 64
  nDarkBV : BitVec 64
  rLenBV : BitVec 64
  sigIn : BitVec 64
  rnIn : BitVec 64
  darkIn : BitVec 64
  gridIn : BitVec 64
  xInPtr : BitVec 64
  yInPtr : BitVec 64
  k012Ptr : BitVec 64
  extPtr : BitVec 64
  arAPtr : BitVec 64
  arIvPtr : BitVec 64
  sxPtr : BitVec 64
  snPtr : BitVec 64
  sigEffPtr : BitVec 64
  maskPtr : BitVec 64
  rnPtr : BitVec 64
  wStackPtr : BitVec 64
  tmpNPtr : BitVec 64
  normsPtr : BitVec 64
  fStackPtr : BitVec 64
  pws : List (BitVec 64)
  cws : List (BitVec 64)
  spc1Len : Nat
  scrLen : Nat
  R : Mem 64 → Prop
  hProbNe : probPtr ≠ 0#64
  hCfgNe : cfgPtr ≠ 0#64
  hSpc1Ne : spc1Ptr ≠ 0#64
  hSpc1LenNe : spc1LenPtr ≠ 0#64
  hScrNe : scrPtr ≠ 0#64
  hn1 : 1 ≤ nBV.toNat
  hnMax : nBV.toNat ≤ bwenMaxDim
  hp1 : 1 ≤ pBV.toNat
  hpMax : pBV.toNat ≤ bwenMaxDim
  hmLe : mBV.toNat ≤ 32
  hmLtN : 1 < nBV.toNat → mBV.toNat < nBV.toNat
  hmZeroIfN1 : nBV.toNat = 1 → mBV.toNat = 0
  harQLe : arQBV.toNat ≤ 8
  harQLtN : 1 < nBV.toNat → arQBV.toNat < nBV.toNat
  harQZeroIfN1 : nBV.toNat = 1 → arQBV.toNat = 0
  hnDarkLe : nDarkBV.toNat ≤ 65535
  hrLenLe : rLenBV.toNat ≤ 65535
  hmCap : ∃ mCap : Nat, mBV.toNat ≤ mCap ∧
    scSpc1MaxBytes nBV.toNat (min spcMaxBw (2 * mCap + 16)) ≤ spc1Len * 8
  hScrCap : scBuildScrF64s nBV.toNat pBV.toNat mBV.toNat ≤ scrLen
  hpLen : 8 + nBV.toNat * pBV.toNat + nBV.toNat ≤ pws.length
  hsigIn : sigIn ≠ 0#64 → ∃ off, off + nBV.toNat ≤ cws.length ∧
    sigIn = cfgPtr + BitVec.ofNat 64 (8 * off)
  hrnIn : rnIn ≠ 0#64 → 1 ≤ rLenBV.toNat ∧ ∃ off, off + rLenBV.toNat ≤ cws.length ∧
    rnIn = cfgPtr + BitVec.ofNat 64 (8 * off)
  hdarkIn : darkIn ≠ 0#64 → 1 ≤ nDarkBV.toNat ∧ ∃ off,
    off + nBV.toNat * nDarkBV.toNat ≤ cws.length ∧
    darkIn = cfgPtr + BitVec.ofNat 64 (8 * off)
  hgridIn : gridIn ≠ 0#64 → ∃ off, off + nBV.toNat ≤ cws.length ∧
    gridIn = cfgPtr + BitVec.ofNat 64 (8 * off)
  hxInPtr : xInPtr = probPtr + BitVec.ofNat 64 (8 * 8)
  hyInPtr : yInPtr = probPtr + BitVec.ofNat 64 (8 * (8 + nBV.toNat * pBV.toNat))
  hk012Ptr : k012Ptr = scrPtr + BitVec.ofNat 64 (8 * 1024)
  hextPtr : extPtr = scrPtr + BitVec.ofNat 64 (8 * 1280)
  harAPtr : arAPtr = scrPtr + BitVec.ofNat 64 (8 * 3584)
  harIvPtr : arIvPtr = scrPtr + BitVec.ofNat 64 (8 * 3664)
  hsxPtr : sxPtr = scrPtr + BitVec.ofNat 64 (8 * 3680)
  hsnPtr : snPtr = scrPtr + BitVec.ofNat 64 (8 * 3712)
  hsigEffPtr : sigEffPtr = scrPtr + BitVec.ofNat 64 (8 * 4096)
  hmaskPtr : maskPtr = scrPtr + BitVec.ofNat 64 (8 * (4096 + nBV.toNat))
  hrnPtr : rnPtr = scrPtr + BitVec.ofNat 64 (8 * (4096 + 2 * nBV.toNat))
  hwStackPtr : wStackPtr = scrPtr + BitVec.ofNat 64 (8 * (4096 + 3 * nBV.toNat))
  htmpNPtr : tmpNPtr = scrPtr + BitVec.ofNat 64 (8 * (4096 + 6 * nBV.toNat))
  hnormsPtr : normsPtr = scrPtr + BitVec.ofNat 64 (8 * (4096 + 8 * nBV.toNat))
  hfStackPtr : fStackPtr = scrPtr + BitVec.ofNat 64 (8 * (4096 + 8 * nBV.toNat + 2 * pBV.toNat))

@[expose] public def BuildCtx.n (C : BuildCtx) : Nat := C.nBV.toNat
@[expose] public def BuildCtx.p (C : BuildCtx) : Nat := C.pBV.toNat
@[expose] public def BuildCtx.mc (C : BuildCtx) : Nat := min 32 (C.mBV.toNat + 8)
@[expose] public def BuildCtx.wMax (C : BuildCtx) : Nat := 2 * C.mc + 1
@[expose] public def BuildCtx.fLen (C : BuildCtx) : Nat := 3 * C.n * C.wMax
@[expose] public def BuildCtx.scrUsed (C : BuildCtx) : Nat := 4096 + 8 * C.n + 2 * C.p + C.fLen
public theorem BuildCtx.scrUsed_le (C : BuildCtx) : C.scrUsed ≤ C.scrLen := by
  have h := C.hScrCap; unfold scBuildScrF64s at h; dsimp only at h
  unfold BuildCtx.scrUsed BuildCtx.fLen BuildCtx.wMax BuildCtx.mc BuildCtx.n BuildCtx.p
  have heq : 4096 + 8 * C.nBV.toNat + 2 * C.pBV.toNat +
      3 * C.nBV.toNat * (2 * min 32 (C.mBV.toNat + 8) + 1) =
      4096 + 3 * C.nBV.toNat * (2 * min 32 (C.mBV.toNat + 8) + 1) +
        8 * C.nBV.toNat + 2 * C.pBV.toNat := by ac_rfl
  exact heq ▸ le_of_add_le_left h
private theorem arQ_lt_n (C : BuildCtx) : C.arQBV.toNat < C.nBV.toNat := by
  by_cases h : 1 < C.nBV.toNat
  · exact C.harQLtN h
  · have h1 := Nat.le_antisymm (Nat.le_of_not_lt h) C.hn1; rw [C.harQZeroIfN1 h1, h1]; decide
@[expose] public def BuildState (C : BuildCtx) (m : Mem 64) : Prop :=
  ∃ (len' : BitVec 64) (spc1Ws scrWs : List (BitVec 64)), spc1Ws.length = C.spc1Len ∧
    scrWs.length = C.scrLen ∧ (array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
      cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆ array64 C.scrPtr scrWs ⋆ C.R) m
@[expose] public def BuildPost (C : BuildCtx) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (m' : Mem 64), BuildState C m' → Q (ok, ()) m'
@[expose] public def BuildSplitState (C : BuildCtx) (m : Mem 64) : Prop := ∃ (len' : BitVec 64)
    (spc1Ws smallW k012W extW araW arivW sxW snW sigW maskW rnW wW tmpW normsW fW tailW :
      List (BitVec 64)),
    spc1Ws.length = C.spc1Len ∧ smallW.length = 1024 ∧ k012W.length = 256 ∧ extW.length = 2304 ∧
    araW.length = 80 ∧ arivW.length = 16 ∧ sxW.length = 32 ∧ snW.length = 384 ∧
    sigW.length = C.n ∧ maskW.length = C.n ∧ rnW.length = C.n ∧ wW.length = 3 * C.n ∧
    tmpW.length = 2 * C.n ∧ normsW.length = 2 * C.p ∧ fW.length = C.fLen ∧
    tailW.length = C.scrLen - C.scrUsed ∧
    (array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆ cell64 C.spc1LenPtr len' ⋆
      array64 C.spc1Ptr spc1Ws ⋆ array64 C.scrPtr smallW ⋆ array64 C.k012Ptr k012W ⋆
      array64 C.extPtr extW ⋆ array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆
      array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆ array64 C.sigEffPtr sigW ⋆
      array64 C.maskPtr maskW ⋆ array64 C.rnPtr rnW ⋆ array64 C.wStackPtr wW ⋆
      array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆ array64 C.fStackPtr fW ⋆
      array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW ⋆ C.R) m
private theorem array64_peel {base : BitVec 64} {xs : List (BitVec 64)} {off len : Nat}
    (h : len ≤ xs.length) : array64 (base + BitVec.ofNat 64 (8 * off)) xs =
      (array64 (base + BitVec.ofNat 64 (8 * off)) (xs.take len) ⋆
        array64 (base + BitVec.ofNat 64 (8 * (off + len))) (xs.drop len)) :=
  array64_split_add base xs off len h

public theorem buildState_to_split {C : BuildCtx} {m : Mem 64} (h : BuildState C m) :
    BuildSplitState C m := by
  rcases h with ⟨len', spc1Ws, scrWs, hspcL, hscrL, hm⟩
  have hU := C.scrUsed_le; unfold BuildCtx.scrUsed at hU
  have hb14 : 4096 + 8 * C.n + 2 * C.p + C.fLen ≤ scrWs.length := hscrL.symm ▸ hU
  have hb13 := le_of_add_le_left hb14; have hb12 := le_of_add_le_left hb13
  have hb11 : 4096 + 6 * C.n + 2 * C.n ≤ scrWs.length := (add_km_mul 4096 C.n 6 2).symm ▸ hb12
  have hb10 := le_of_add_le_left hb11
  have hb9 : 4096 + 3 * C.n + 3 * C.n ≤ scrWs.length := (add_km_mul 4096 C.n 3 3).symm ▸ hb10
  have hb8 := le_of_add_le_left hb9
  have hb7 : 4096 + 2 * C.n + C.n ≤ scrWs.length := (add_k_mul 4096 C.n 2).symm ▸ hb8
  have hb6 := le_of_add_le_left hb7
  have hb5 : 4096 + C.n + C.n ≤ scrWs.length :=
    (Nat.add_assoc 4096 C.n C.n ▸ (Nat.two_mul C.n).symm ▸ hb6)
  have hb4 := le_of_add_le_left hb5; have hb3 := le_of_add_le_left hb4
  have hd : ∀ k, k ≤ 4096 → k ≤ scrWs.length := fun _ hk => Nat.le_trans hk hb3
  have hp : ∀ off len : Nat, off + len ≤ scrWs.length →
      array64 (C.scrPtr + BitVec.ofNat 64 (8 * off)) (scrWs.drop off) =
        (array64 (C.scrPtr + BitVec.ofNat 64 (8 * off)) ((scrWs.drop off).take len) ⋆
          array64 (C.scrPtr + BitVec.ofNat 64 (8 * (off + len))) (scrWs.drop (off + len))) :=
    fun off len h => by
      rw [array64_peel (len := len) (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' h),
        List.drop_drop]
  have hall : array64 C.scrPtr scrWs = (array64 C.scrPtr (scrWs.take 1024) ⋆
      array64 C.k012Ptr ((scrWs.drop 1024).take 256) ⋆
      array64 C.extPtr ((scrWs.drop 1280).take 2304) ⋆
      array64 C.arAPtr ((scrWs.drop 3584).take 80) ⋆
      array64 C.arIvPtr ((scrWs.drop 3664).take 16) ⋆ array64 C.sxPtr ((scrWs.drop 3680).take 32) ⋆
      array64 C.snPtr ((scrWs.drop 3712).take 384) ⋆
      array64 C.sigEffPtr ((scrWs.drop 4096).take C.n) ⋆
      array64 C.maskPtr ((scrWs.drop (4096 + C.n)).take C.n) ⋆
      array64 C.rnPtr ((scrWs.drop (4096 + 2 * C.n)).take C.n) ⋆
      array64 C.wStackPtr ((scrWs.drop (4096 + 3 * C.n)).take (3 * C.n)) ⋆
      array64 C.tmpNPtr ((scrWs.drop (4096 + 6 * C.n)).take (2 * C.n)) ⋆
      array64 C.normsPtr ((scrWs.drop (4096 + 8 * C.n)).take (2 * C.p)) ⋆
      array64 C.fStackPtr ((scrWs.drop (4096 + 8 * C.n + 2 * C.p)).take C.fLen) ⋆
      array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) (scrWs.drop C.scrUsed)) := by
    rw [C.hk012Ptr, C.hextPtr, C.harAPtr, C.harIvPtr, C.hsxPtr, C.hsnPtr, C.hsigEffPtr, C.hmaskPtr,
      C.hrnPtr, C.hwStackPtr, C.htmpNPtr, C.hnormsPtr, C.hfStackPtr,
      array64_split_at C.scrPtr scrWs 1024 (hd _ (by decide)), hp 1024 256 (hd _ (by decide)),
      hp 1280 2304 (hd _ (by decide)), hp 3584 80 (hd _ (by decide)), hp 3664 16 (hd _ (by decide)),
      hp 3680 32 (hd _ (by decide)), hp 3712 384 hb3, hp 4096 C.n hb4, hp (4096 + C.n) C.n hb5,
      show 4096 + C.n + C.n = 4096 + 2 * C.n from by rw [Nat.add_assoc, ← Nat.two_mul],
      hp (4096 + 2 * C.n) C.n hb7, add_k_mul 4096 C.n 2, hp (4096 + 3 * C.n) (3 * C.n) hb9,
      add_km_mul 4096 C.n 3 3, hp (4096 + 6 * C.n) (2 * C.n) hb11, add_km_mul 4096 C.n 6 2,
      hp (4096 + 8 * C.n) (2 * C.p) hb13, hp (4096 + 8 * C.n + 2 * C.p) C.fLen hb14]
    unfold BuildCtx.scrUsed BuildCtx.n BuildCtx.p; fperm
  refine ⟨len', spc1Ws, scrWs.take 1024, (scrWs.drop 1024).take 256, (scrWs.drop 1280).take 2304,
    (scrWs.drop 3584).take 80, (scrWs.drop 3664).take 16, (scrWs.drop 3680).take 32,
    (scrWs.drop 3712).take 384, (scrWs.drop 4096).take C.n, (scrWs.drop (4096 + C.n)).take C.n,
    (scrWs.drop (4096 + 2 * C.n)).take C.n, (scrWs.drop (4096 + 3 * C.n)).take (3 * C.n),
    (scrWs.drop (4096 + 6 * C.n)).take (2 * C.n), (scrWs.drop (4096 + 8 * C.n)).take (2 * C.p),
    (scrWs.drop (4096 + 8 * C.n + 2 * C.p)).take C.fLen, scrWs.drop C.scrUsed, hspcL,
    List.length_take_of_le (hd _ (by decide)), len_drop_take (hd _ (by decide)),
    len_drop_take (hd _ (by decide)), len_drop_take (hd _ (by decide)),
    len_drop_take (hd _ (by decide)), len_drop_take (hd _ (by decide)), len_drop_take hb3,
    len_drop_take hb4, len_drop_take hb5, len_drop_take hb7, len_drop_take hb9,
    len_drop_take hb11, len_drop_take hb13, len_drop_take hb14, hscrL ▸ List.length_drop, ?_⟩
  rw [hall] at hm; exact sep_cast hm (by fperm)

public theorem buildSplitState_to_state {C : BuildCtx} {m : Mem 64} (h : BuildSplitState C m) :
    BuildState C m := by
  rcases h with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  have hU := C.scrUsed_le
  let full := smallW ++ k012W ++ extW ++ araW ++ arivW ++ sxW ++ snW ++ sigW ++ maskW ++
    rnW ++ wW ++ tmpW ++ normsW ++ fW ++ tailW
  have h2n : 4096 + C.nBV.toNat + C.nBV.toNat = 4096 + 2 * C.nBV.toNat := by
    rw [Nat.add_assoc, ← Nat.two_mul]
  have hjoin : (array64 C.scrPtr smallW ⋆ array64 C.k012Ptr k012W ⋆ array64 C.extPtr extW ⋆
      array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆ array64 C.sxPtr sxW ⋆
      array64 C.snPtr snW ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
      array64 C.rnPtr rnW ⋆ array64 C.wStackPtr wW ⋆ array64 C.tmpNPtr tmpW ⋆
      array64 C.normsPtr normsW ⋆ array64 C.fStackPtr fW ⋆
      array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW) = array64 C.scrPtr full := by
    rw [C.hk012Ptr, C.hextPtr, C.harAPtr, C.harIvPtr, C.hsxPtr, C.hsnPtr,
      C.hsigEffPtr, C.hmaskPtr, C.hrnPtr, C.hwStackPtr, C.htmpNPtr, C.hnormsPtr, C.hfStackPtr]
    dsimp only [full]; repeat rw [array64_append]
    simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      BuildCtx.scrUsed, BuildCtx.n, BuildCtx.p]
    rw [show 1024 + 256 = 1280 from rfl, show 1280 + 2304 = 3584 from rfl,
      show 3584 + 80 = 3664 from rfl, show 3664 + 16 = 3680 from rfl,
      show 3680 + 32 = 3712 from rfl, show 3712 + 384 = 4096 from rfl, h2n,
      add_k_mul 4096 C.nBV.toNat 2, add_km_mul 4096 C.nBV.toNat 3 3,
      add_km_mul 4096 C.nBV.toNat 6 2]
  refine ⟨len', spc1Ws, full, hspcL, by
    simp only [full, List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, BuildCtx.scrUsed, BuildCtx.n, BuildCtx.p] at hU ⊢
    rw [show 1024 + 256 = 1280 from rfl, show 1280 + 2304 = 3584 from rfl,
      show 3584 + 80 = 3664 from rfl, show 3664 + 16 = 3680 from rfl,
      show 3680 + 32 = 3712 from rfl, show 3712 + 384 = 4096 from rfl, h2n,
      add_k_mul 4096 C.nBV.toNat 2, add_km_mul 4096 C.nBV.toNat 3 3,
      add_km_mul 4096 C.nBV.toNat 6 2]
    exact Nat.add_sub_of_le hU, ?_⟩
  rw [← hjoin]; exact sep_cast hm (by fperm)

public theorem buildPost_of_split {C : BuildCtx} {Q : Post [.bool]} (hQ : BuildPost C Q)
    (ok : Bool) {m : Mem 64} (h : BuildSplitState C m) : Q (ok, ()) m :=
  hQ ok m (buildSplitState_to_state h)

public theorem BuildSplitState.focus_core {C : BuildCtx} {m : Mem 64} (h : BuildSplitState C m) :
    ∃ (len0 : BitVec 64) (spc1Ws sigW maskW rnW wW tmpW normsW fW : List (BitVec 64))
      (F : Mem 64 → Prop),
      spc1Ws.length = C.spc1Len ∧ sigW.length = C.n ∧ maskW.length = C.n ∧ rnW.length = C.n ∧
      wW.length = 3 * C.n ∧ tmpW.length = 2 * C.n ∧ normsW.length = 2 * C.p ∧ fW.length = C.fLen ∧
      (array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆ cell64 C.spc1LenPtr len0 ⋆
        array64 C.spc1Ptr spc1Ws ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
        array64 C.rnPtr rnW ⋆ array64 C.wStackPtr wW ⋆ array64 C.tmpNPtr tmpW ⋆
        array64 C.normsPtr normsW ⋆ array64 C.fStackPtr fW ⋆ F) m ∧
      ∀ (len' : BitVec 64) (spc1' sig' mask' rn' w' tmp' norms' f' : List (BitVec 64))
        (m' : Mem 64),
        spc1'.length = C.spc1Len → sig'.length = C.n → mask'.length = C.n → rn'.length = C.n →
        w'.length = 3 * C.n → tmp'.length = 2 * C.n → norms'.length = 2 * C.p → f'.length = C.fLen →
        (array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆ cell64 C.spc1LenPtr len' ⋆
          array64 C.spc1Ptr spc1' ⋆ array64 C.sigEffPtr sig' ⋆ array64 C.maskPtr mask' ⋆
          array64 C.rnPtr rn' ⋆ array64 C.wStackPtr w' ⋆ array64 C.tmpNPtr tmp' ⋆
          array64 C.normsPtr norms' ⋆ array64 C.fStackPtr f' ⋆ F) m' →
        BuildSplitState C m' := by
  rcases h with ⟨len0, spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  let F : Mem 64 → Prop :=
    array64 C.scrPtr smallW ⋆ array64 C.k012Ptr k012W ⋆ array64 C.extPtr extW ⋆
      array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆ array64 C.sxPtr sxW ⋆
      array64 C.snPtr snW ⋆ array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW ⋆ C.R
  refine ⟨len0, spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F, hspcL, h7, h8, h9, h10, h11,
    h12, h13, sep_cast hm (by dsimp only [F]; fperm),
    fun len' spc1' sig' mask' rn' w' tmp' norms' f' m' hs h7' h8' h9' h10' h11' h12' h13' hm' =>
      ⟨len', spc1', smallW, k012W, extW, araW, arivW, sxW, snW, sig', mask', rn', w', tmp',
        norms', f', tailW, hs, h0, h1, h2, h3, h4, h5, h6, h7', h8', h9', h10', h11', h12', h13',
        h14, sep_cast hm' (by dsimp only [F]; fperm)⟩⟩

/-! ## 3. `c0_subexpr!` Anchors for `bwen_spectral_build_banded_L_body` -/

c0_subexpr! buildAfterGuardsSub from bwen_spectral_build_banded_L_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

c0_subexpr! buildPrepSub from buildAfterGuardsSub at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

c0_subexpr! buildPostCapSub from buildPrepSub at
  [to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0,
   after_call "bwen_sc_cap_sigma_and_spikes", to_jnz 1, jnzT]

c0_subexpr! buildModeDispatchSub from buildPostCapSub at [to_group 1, body 0, to_group 1, body 0]
c0_subexpr! buildNonIdSub from buildModeDispatchSub at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0]
c0_subexpr! buildAr8Sub from buildNonIdSub at [to_group 1, entry, to_group 1, body 0]
c0_subexpr! buildAr8MsSub from buildNonIdSub at
  [to_group 1, entry, to_group 1, entry, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzT]
c0_subexpr! buildAr8MsLoopSub from buildAr8MsSub at
  [after_call "bwen_sc_ar_levinson_durbin", to_jnz 1, jnzT, to_group 1, body 0, to_group 1, body 0,
   after_call "bwen_sc_ms_smooth_kernel", to_jnz 1, jnzT,
   after_call "bwen_sc_build_edge_extrap", to_jnz 1, jnzT,
   after_call "bwen_sc_compose_filter", to_jnz 1, jnzT]
c0_subexpr! buildMs012Sub from buildNonIdSub at
  [to_group 1, entry, to_group 1, entry, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzF]
c0_subexpr! buildMsBlkLoopSub from buildMs012Sub at
  [to_group 1, body 0, to_group 1, body 0, after_call "bwen_sc_ms_deriv_kernels", to_jnz 1, jnzT,
   after_call "bwen_sc_build_edge_extrap", to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF]
c0_subexpr! buildMsBlkBodySub from buildMsBlkLoopSub at [to_group 1, body 0, to_jnz 1, jnzT]
c0_subexpr! buildMsBlkCLoopSub from buildMsBlkBodySub at
  [after_call "bwen_sc_compose_filter", to_jnz 1, jnzT,
   after_call "bwen_sc_colored_var_banded", to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF]
c0_subexpr! buildMsBlkPostCSub from buildMsBlkBodySub at
  [after_call "bwen_sc_compose_filter", to_jnz 1, jnzT,
   after_call "bwen_sc_colored_var_banded", to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF]
c0_subexpr! buildMsPostBlkSub from buildMsBlkLoopSub at [to_group 1, body 0, to_jnz 1, jnzF]

/-! ## 4. Callee Framing Wrappers & Bit-Packing Helpers -/

public theorem call_sort_f64_prefix {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {arrPtr nBV : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [] → Expr Val Cont bs}
    (hnMax : nBV.toNat ≤ bwenMaxDim) (hle : nBV.toNat ≤ ws.length)
    (hm : (array64 arrPtr ws ⋆ R) m)
    (hk : ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length → (array64 arrPtr ws' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64]) "bwen_sc_sort_f64"
      (Arg.var arrPtr, Arg.var nBV, ()) k) m := by
  refine head_wp_call (vs := (arrPtr, nBV, ())) rfl (hSort _ m _ X ⟨fun _ => hk ws m rfl hm, ?_⟩)
  intro _ _
  have hsp : (array64 arrPtr (ws.take nBV.toNat) ⋆
      (array64 (arrPtr + BitVec.ofNat 64 (8 * nBV.toNat)) (ws.drop nBV.toNat) ⋆ R)) m := by
    rw [array64_split_at arrPtr ws nBV.toNat hle] at hm; exact sep_cast hm (by fperm)
  refine ⟨hnMax, ws.take nBV.toNat, _, hsp, List.length_take_of_le hle,
    fun wsP m' hwsPL hm' => ?_⟩
  refine hk (wsP ++ ws.drop nBV.toNat) m'
    (by rw [List.length_append, hwsPL, List.length_drop]; exact Nat.add_sub_of_le hle) ?_
  rw [array64_append, hwsPL]; exact sep_cast hm' (by fperm)

public theorem call_ar_ld {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hAR : Γ.Has "bwen_sc_ar_levinson_durbin" bwenScArLevinsonDurbinSpec)
    {rnPtr q aPtr ivPtr : BitVec 64} {rws aws ivws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont bs}
    (hrL : q.toNat + 1 ≤ rws.length)
    (haL : (q.toNat + 1) * 8 ≤ aws.length) (hivL : q.toNat + 1 ≤ ivws.length)
    (hm : (array64 aPtr aws ⋆ array64 ivPtr ivws ⋆ array64 rnPtr rws ⋆ R) m)
    (hk : ∀ (ok : Bool) (aws' ivws' : List (BitVec 64)) (m' : Mem 64),
      aws'.length = aws.length → ivws'.length = ivws.length →
      (array64 aPtr aws' ⋆ array64 ivPtr ivws' ⋆ array64 rnPtr rws ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, i64]) "bwen_sc_ar_levinson_durbin"
      (Arg.var rnPtr, Arg.var q, Arg.var aPtr, Arg.var ivPtr, ()) k) m := by
  refine head_wp_call (vs := (rnPtr, q, aPtr, ivPtr, ())) rfl
    (hAR _ m _ X ⟨fun _ => hk false aws ivws m rfl rfl hm, fun _ _ _ _ => ?_⟩)
  exact ⟨rws, aws, ivws, R, hm, hrL, haL, hivL, hk⟩

public theorem nat_testBit_false_of_lt {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl
public theorem bv64_bit_zero_of_lt (x : BitVec 64) (k i : Nat) (hi : i < 64)
    (hlt : x.toNat < 2 ^ k) (hle : k ≤ i) : x[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  exact nat_testBit_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle))
public theorem bv64_mask8_bit (i : Nat) (hi : i < 64) :
    (255#64 : BitVec 64)[i] = decide (i < 8) := by
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
  exact Nat.testBit_two_pow_sub_one 8 i
public theorem bv64_mask32_bit (i : Nat) (hi : i < 64) :
    (0xFFFFFFFF#64 : BitVec 64)[i] = decide (i < 32) := by
  simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
  exact Nat.testBit_two_pow_sub_one 32 i

/-! ## 5. Remaining Callee Wrappers (`ms_smooth`, `ms_deriv`, `edge_extrap`, `compose`, `cvar`) -/
private theorem call_ms_smooth {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hSmooth : Γ.Has "bwen_sc_ms_smooth_kernel" bwenScMsSmoothKernelSpec)
    {mW deg alpha ord outPtr scrPtr : BitVec 64} {ows sws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont bs}
    (hoL : 2 * mW.toNat + 1 ≤ ows.length) (hsL : 600 ≤ sws.length)
    (hm : (array64 outPtr ows ⋆ array64 scrPtr sws ⋆ R) m)
    (hk : ∀ (ok : Bool) (ows' sws' : List (BitVec 64)) (m' : Mem 64),
      ows'.length = ows.length → sws'.length = sws.length →
      (array64 outPtr ows' ⋆ array64 scrPtr sws' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, f64, i64, i64, i64]) "bwen_sc_ms_smooth_kernel"
      (Arg.var mW, Arg.var deg, Arg.var alpha, Arg.imm ord, Arg.var outPtr, Arg.var scrPtr, ()) k)
      m := by
  refine head_wp_call (vs := (mW, deg, alpha, ord, outPtr, scrPtr, ())) rfl
    (hSmooth _ m _ X ⟨fun _ => hk false ows sws m rfl rfl hm, fun _ _ _ => ?_⟩)
  exact ⟨ows, sws, R, hm, hoL, hsL, hk⟩
private theorem call_ms_deriv {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hDeriv : Γ.Has "bwen_sc_ms_deriv_kernels" bwenScMsDerivKernelsSpec)
    {mdm alpha dx outPtr scrPtr : BitVec 64} {ows sws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont bs}
    {mv : Nat} (hmvEq : (mdm &&& 255#64).toNat = mv)
    (hoL : 3 * (2 * mv + 1) ≤ ows.length) (hsL : 1024 ≤ sws.length)
    (hm : (array64 outPtr ows ⋆ array64 scrPtr sws ⋆ R) m)
    (hk : ∀ (ok : Bool) (ows' sws' : List (BitVec 64)) (m' : Mem 64),
      ows'.length = ows.length → sws'.length = sws.length →
      (array64 outPtr ows' ⋆ array64 scrPtr sws' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, f64, f64, i64, i64]) "bwen_sc_ms_deriv_kernels"
      (Arg.var mdm, Arg.var alpha, Arg.var dx, Arg.var outPtr, Arg.var scrPtr, ()) k) m := by
  refine head_wp_call (vs := (mdm, alpha, dx, outPtr, scrPtr, ())) rfl
    (hDeriv _ m _ X ⟨fun _ => hk false ows sws m rfl rfl hm, fun _ _ _ _ => ?_⟩)
  rw [hmvEq]; exact ⟨ows, sws, R, hm, hoL, hsL, hk⟩
private theorem ext_buf_bd {n mv len : Nat} (hmv : mv ≤ 32) (hl : 2112 ≤ len) :
    2 * mv * min n (max (mv + 1) 2) ≤ len := by
  have hmax : max (mv + 1) 2 ≤ 33 := Nat.max_le.mpr ⟨Nat.add_le_add_right hmv 1, by decide⟩
  exact Nat.le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmv) (Nat.le_trans (Nat.min_le_right _ _) hmax)) hl
private theorem call_edge_extrap {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hExtrap : Γ.Has "bwen_sc_build_edge_extrap" bwenScBuildEdgeExtrapSpec)
    {cfgPtr gridPtr nBV mvBV outPtr scrPtr : BitVec 64} {cws ows sws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont bs}
    (hnMax : nBV.toNat ≤ bwenMaxDim)
    (hgrid : gridPtr ≠ 0#64 → ∃ off, off + nBV.toNat ≤ cws.length ∧
      gridPtr = cfgPtr + BitVec.ofNat 64 (8 * off))
    (hoL : 2112 ≤ ows.length) (hsL : 256 ≤ sws.length)
    (hm : (array64 outPtr ows ⋆ array64 scrPtr sws ⋆ array64 cfgPtr cws ⋆ R) m)
    (hk : ∀ (ok : Bool) (ows' sws' : List (BitVec 64)) (m' : Mem 64),
      ows'.length = ows.length → sws'.length = sws.length →
      (array64 outPtr ows' ⋆ array64 scrPtr sws' ⋆ array64 cfgPtr cws ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, i64, i64]) "bwen_sc_build_edge_extrap"
      (Arg.var gridPtr, Arg.var nBV, Arg.var mvBV, Arg.var outPtr, Arg.var scrPtr, ()) k) m := by
  refine head_wp_call (vs := (gridPtr, nBV, mvBV, outPtr, scrPtr, ())) rfl
    (hExtrap _ m _ X ⟨fun _ => hk false ows sws m rfl rfl hm, fun _ _ _ hmv => ?_⟩)
  have hextBd := ext_buf_bd (n := nBV.toNat) hmv hoL
  by_cases hg : gridPtr = 0#64
  · refine ⟨hnMax, [], ows, sws, array64 cfgPtr cws ⋆ R,
      by rw [ite_eq_left hg]; exact sep_cast hm (by fperm), fun h => absurd hg h, hextBd, hsL,
      fun ok ows' sws' m' ho' hs' hm' => by
        rw [ite_eq_left hg] at hm'; exact hk ok ows' sws' m' ho' hs' (sep_cast hm' (by fperm))⟩
  · obtain ⟨off, hoffBd, hgp⟩ := hgrid hg
    have hCsp := array64_slice_split cfgPtr cws off nBV.toNat hoffBd; rw [← hgp] at hCsp
    let gWs := (cws.drop off).take nBV.toNat
    let Rc : Mem 64 → Prop := array64 cfgPtr (cws.take off) ⋆
      array64 (cfgPtr + BitVec.ofNat 64 (8 * (off + nBV.toNat))) (cws.drop (off + nBV.toNat)) ⋆ R
    refine ⟨hnMax, gWs, ows, sws, Rc,
      by rw [ite_eq_right hg]; rw [hCsp] at hm; exact sep_cast hm (by dsimp only [Rc, gWs]; fperm),
      (fun _ => len_drop_take hoffBd), hextBd, hsL,
      fun ok ows' sws' m' ho' hs' hm' => by
        rw [ite_eq_right hg] at hm'; refine hk ok ows' sws' m' ho' hs' ?_
        rw [hCsp]; exact sep_cast hm' (by dsimp only [Rc, gWs]; fperm)⟩
private theorem call_compose_filter {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec)
    {kerPtr extPtr nBV mvBV outPtr : BitVec 64} {kws ews ows : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont bs}
    (hnMax : nBV.toNat ≤ bwenMaxDim) (hkL : 2 * mvBV.toNat + 1 ≤ kws.length)
    (heL : 2112 ≤ ews.length) (hoL : nBV.toNat * (2 * mvBV.toNat + 1) ≤ ows.length)
    (hm : (array64 outPtr ows ⋆ array64 kerPtr kws ⋆ array64 extPtr ews ⋆ R) m)
    (hk : ∀ (ok : Bool) (ows' : List (BitVec 64)) (m' : Mem 64), ows'.length = ows.length →
      (array64 outPtr ows' ⋆ array64 kerPtr kws ⋆ array64 extPtr ews ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, i64, i64]) "bwen_sc_compose_filter"
      (Arg.var kerPtr, Arg.var extPtr, Arg.var nBV, Arg.var mvBV, Arg.var outPtr, ()) k) m := by
  refine head_wp_call (vs := (kerPtr, extPtr, nBV, mvBV, outPtr, ())) rfl
    (hComp _ m _ X ⟨fun _ => hk false ows m rfl hm, fun _ _ _ hmv => ?_⟩)
  have hextBd := ext_buf_bd (n := nBV.toNat) hmv heL
  by_cases he : extPtr = 0#64
  · refine ⟨hnMax, kws, ews, ows, array64 extPtr ews ⋆ R,
      by rw [ite_eq_left he]; exact sep_cast hm (by fperm), hkL, fun h => absurd he h, hoL,
      fun ok ows' m' ho' hm' => by
        rw [ite_eq_left he] at hm'; exact hk ok ows' m' ho' (sep_cast hm' (by fperm))⟩
  · refine ⟨hnMax, kws, ews, ows, R, by rw [ite_eq_right he]; exact hm, hkL, fun _ => hextBd, hoL,
      fun ok ows' m' ho' hm' => by rw [ite_eq_right he] at hm'; exact hk ok ows' m' ho' hm'⟩
private theorem call_colored_var {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    (hCVar : Γ.Has "bwen_sc_colored_var_banded" bwenScColoredVarBandedSpec)
    {fPtr sigPtr rnPtr nAndM vPtr tmpPtr : BitVec 64}
    {fws sws rws vws tws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont bs} {n mv : Nat}
    (hnMax : n ≤ bwenMaxDim) (hnEq : (nAndM &&& 0xFFFFFFFF#64).toNat = n)
    (hmvEq : (nAndM >>> 32#64).toNat = mv)
    (hfL : n * (2 * mv + 1) ≤ fws.length) (hsL : n ≤ sws.length) (hrL : n ≤ rws.length)
    (hvL : n ≤ vws.length) (htL : 2 * mv + 1 ≤ tws.length)
    (hm : (array64 vPtr vws ⋆ array64 tmpPtr tws ⋆ array64 fPtr fws ⋆
      array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ R) m)
    (hk : ∀ (ok : Bool) (vws' tws' : List (BitVec 64)) (m' : Mem 64),
      vws'.length = vws.length → tws'.length = tws.length →
      (array64 vPtr vws' ⋆ array64 tmpPtr tws' ⋆ array64 fPtr fws ⋆
        array64 sigPtr sws ⋆ array64 rnPtr rws ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call («as» := [i64, i64, i64, i64, i64, i64]) "bwen_sc_colored_var_banded"
      (Arg.var fPtr, Arg.var sigPtr, Arg.var rnPtr, Arg.var nAndM, Arg.var vPtr, Arg.var tmpPtr, ())
      k) m := by
  refine head_wp_call (vs := (fPtr, sigPtr, rnPtr, nAndM, vPtr, tmpPtr, ())) rfl
    (hCVar _ m _ X ⟨fun _ => hk false vws tws m rfl rfl hm, fun _ _ _ _ _ _ _ => ?_⟩)
  rw [hnEq, hmvEq]; exact ⟨hnMax, fws, sws, rws, vws, tws, R, hm, hfL, hsL, hrL, hvL, htL, hk⟩

/-! ## 8. Branch 4: `AR8_MS` (`buildAr8MsLoopSub`, `buildAr8MsSub`) -/
private theorem build_ar8_ms_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {nBV arQBV arAPtr arIvPtr sigEffPtr wStackPtr fStackPtr maskPtr : BitVec 64}
    {muBV filtMBV w0BV whBV f0TmpPtr : BitVec 64}
    {Jm : Tup Cont [[i64, i64, i64]]}
    {araW arivW sigW maskW wW fMainW f0W : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hnMax : nBV.toNat ≤ bwenMaxDim) (harQLe : arQBV.toNat ≤ 8)
    (hmuLe : muBV.toNat ≤ 16) (hfmEq : filtMBV.toNat = muBV.toNat + arQBV.toNat)
    (hw0Eq : w0BV.toNat = 2 * muBV.toNat + 1) (hwhEq : whBV.toNat = 2 * filtMBV.toNat + 1)
    (haraL : araW.length = 80) (harivL : arivW.length = 16)
    (hsigL : sigW.length = nBV.toNat) (hmaskL : maskW.length = nBV.toNat)
    (hwL : nBV.toNat ≤ wW.length)
    (hfMainL : fMainW.length = nBV.toNat * whBV.toNat)
    (hf0L : f0W.length = nBV.toNat * w0BV.toNat)
    (hm : (array64 fStackPtr fMainW ⋆ array64 f0TmpPtr f0W ⋆ array64 arAPtr araW ⋆
      array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
      array64 wStackPtr wW ⋆ R) mem)
    (hJm : ∀ (iV : BitVec 64) (wW' fMainW' : List (BitVec 64)) (m' : Mem 64),
      wW'.length = wW.length → fMainW'.length = fMainW.length →
      (array64 fStackPtr fMainW' ⋆ array64 f0TmpPtr f0W ⋆ array64 arAPtr araW ⋆
        array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
        array64 wStackPtr wW' ⋆ R) m' → Jm.fst (iV, 1#64, filtMBV, ()) m') :
    wp Γ Q X (buildAr8MsLoopSub nBV arQBV arAPtr arIvPtr sigEffPtr wStackPtr fStackPtr maskPtr
      Jm muBV filtMBV w0BV whBV f0TmpPtr) mem := by
  unfold buildAr8MsLoopSub; unfold bwenMaxDim at hnMax
  have h0 : (0 : BitVec 64).toNat = 0 := rfl; have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hfm24 : filtMBV.toNat ≤ 24 := hfmEq.symm ▸ Nat.add_le_add hmuLe harQLe
  have hwh65 : whBV.toNat ≤ 65 := hwhEq.symm ▸ Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.le_trans hfm24 (by decide : 24 ≤ 32))) 1
  have hw033 : w0BV.toNat ≤ 33 := hw0Eq.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmuLe) 1
  sym =>
    floop_inv (inv := fun (i, ()) mi => i.toNat ≤ nBV.toNat ∧
        ∃ wW1 fM1 : List (BitVec 64), wW1.length = wW.length ∧ fM1.length = fMainW.length ∧
          (array64 fStackPtr fM1 ⋆ array64 f0TmpPtr f0W ⋆ array64 arAPtr araW ⋆
            array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
            array64 wStackPtr wW1 ⋆ R) mi) (μ := fun (i, ()) => nBV.toNat - i.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, wW, fMainW, rfl, rfl, hm⟩
    · ftactic =>
      rename_i mi ihi hiLe wW1 fM1 hw1L hf1L hmi; sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < nBV.toNat := by assumption
          have hiMax : i.toNat ≤ 1048576 := Nat.le_trans (Nat.le_of_lt hiLt) hnMax
          have hiInc := bv_inc_n hiLt hnMax; have hwhBd := Nat.mul_le_mul hiMax hwh65
          have hw0Bd := Nat.mul_le_mul hiMax hw033
          obtain ⟨hrowWs0, Fh, hhrowL0, hFsp, hFjoin⟩ := array64_row_focus (base := fStackPtr)
            (xs := fM1) (iBV := i) (wBV := whBV) (n := nBV.toNat) (w := whBV.toNat) hiLt rfl
            (Nat.lt_of_le_of_lt hwhBd (by decide)) (hf1L.symm ▸ hfMainL.symm ▸ Nat.le_refl _)
          obtain ⟨f0rowWs, F0, hf0rowL, hF0sp, _⟩ := array64_row_focus (base := f0TmpPtr)
            (xs := f0W) (iBV := i) (wBV := w0BV) (n := nBV.toNat) (w := w0BV.toNat)
            hiLt rfl (Nat.lt_of_le_of_lt hw0Bd (by decide)) (hf0L.symm ▸ Nat.le_refl _)
          let hrowPtr := fStackPtr + i * whBV * 8; let f0rowPtr := f0TmpPtr + i * w0BV * 8
          let Rrow : Mem 64 → Prop := Fh ⋆ F0 ⋆ R
          have hmi' : (array64 hrowPtr hrowWs0 ⋆ array64 f0rowPtr f0rowWs ⋆ array64 arAPtr araW ⋆
              array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
              array64 wStackPtr wW1 ⋆ Rrow) mi := by
            rw [hFsp, hF0sp] at hmi
            exact sep_cast hmi (by dsimp only [Rrow, hrowPtr, f0rowPtr]; fperm)
          clear hmi; sym =>
            fsteps_nogrp
            floop_inv (inv := fun (t, ()) mt => t.toNat ≤ whBV.toNat ∧
                ∃ hrowWs : List (BitVec 64), hrowWs.length = whBV.toNat ∧
                  (array64 hrowPtr hrowWs ⋆ array64 f0rowPtr f0rowWs ⋆ array64 arAPtr araW ⋆
                    array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
                    array64 wStackPtr wW1 ⋆ Rrow) mt) (μ := fun (t, ()) => whBV.toNat - t.toNat)
            · fjump; tactic => exact ⟨Nat.zero_le _, hrowWs0, hhrowL0, hmi'⟩
            · ftactic =>
              rename_i mt iht htLe hrowWs hhrowL hmt; sym =>
                fsteps_nogrp
                · tactic => exact dec_sub_n (by assumption) (Nat.le_trans hwh65 (by decide))
                · tactic =>
                  rename_i pkT _ hpkT hmT
                  exact ⟨inc_le_n (by assumption) (Nat.le_trans hwh65 (by decide)), pkT,
                    hpkT.trans hhrowL, sep_cast hmT (by fperm)⟩
                · fjoin_same (fun (kk0 : BitVec 64) =>
                    kk0.toNat = if muBV.toNat < i.toNat then i.toNat - muBV.toNat else 0)
                  · ftactic =>
                    rename_i kk0 hkk0; sym =>
                      fsteps_nogrp
                      fjoin_same (fun (k1 : BitVec 64) =>
                        k1.toNat = min nBV.toNat (i.toNat + muBV.toNat + 1))
                      · ftactic =>
                        rename_i k1 hk1
                        have hkk0Lo : i.toNat ≤ kk0.toNat + muBV.toNat := ite_sub_add_ge hkk0
                        have hkk0Le1 : kk0.toNat ≤ k1.toNat := ite_sub_le_min hkk0 hk1 hiLt
                        have hk1N : k1.toNat ≤ nBV.toNat := hk1 ▸ Nat.min_le_left _ _
                        have hk1IM : k1.toNat ≤ i.toNat + muBV.toNat + 1 :=
                          hk1 ▸ Nat.min_le_right _ _
                        sym =>
                          fsteps_nogrp
                          floop_inv (inv := fun (kk, ()) mkk => kk0.toNat ≤ kk.toNat ∧
                              kk.toNat ≤ k1.toNat ∧ ∃ hrowWs1 : List (BitVec 64),
                                hrowWs1.length = whBV.toNat ∧ (array64 hrowPtr hrowWs1 ⋆
                                  array64 f0rowPtr f0rowWs ⋆ array64 arAPtr araW ⋆
                                  array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆
                                  array64 maskPtr maskW ⋆ array64 wStackPtr wW1 ⋆ Rrow) mkk)
                            (μ := fun (kk, ()) => k1.toNat - kk.toNat)
                          · fjump; tactic => exact ⟨Nat.le_refl _, hkk0Le1, hrowWs, hhrowL, hmt⟩
                          · ftactic =>
                            rename_i mkk ihkk hkkGe hkkLe hrowWs1 hhrowL1 hmkk; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hkkLt : kk.toNat < k1.toNat := by assumption
                                have ⟨hkkLtN, hkkInc, hkkMu, hkkMuLt, hkkFm, hkkFmLt⟩ :=
                                  ar8_ms_kk_bds hnMax hmuLe hfm24
                                    (hfmEq.symm ▸ Nat.le_add_right _ _) hsigL
                                    (hf0rowL.trans hw0Eq) (hhrowL1.trans hwhEq) hk1N hk1IM
                                    (Nat.le_trans hkk0Lo (Nat.add_le_add_right hkkGe _)) hkkLt
                                sym =>
                                  fsteps_nogrp
                                  fjoin_same (fun (ord : BitVec 64) =>
                                    ord.toNat ≤ kk.toNat ∧ ord.toNat ≤ arQBV.toNat)
                                  · ftactic =>
                                    rename_i ord hordK hordQ
                                    have hord9 : ord.toNat + 1 ≤ 1048576 := Nat.le_trans
                                      (Nat.add_le_add_right (Nat.le_trans hordQ harQLe) 1)
                                      (by decide)
                                    sym =>
                                      fsteps_nogrp
                                      floop_inv (inv := fun (jj, ()) mjj => 1 ≤ jj.toNat ∧
                                          jj.toNat ≤ ord.toNat + 1 ∧ ∃ hrowWs2 : List (BitVec 64),
                                            hrowWs2.length = whBV.toNat ∧ (array64 hrowPtr hrowWs2 ⋆
                                              array64 f0rowPtr f0rowWs ⋆ array64 arAPtr araW ⋆
                                              array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆
                                              array64 maskPtr maskW ⋆ array64 wStackPtr wW1 ⋆
                                              Rrow) mjj)
                                        (μ := fun (jj, ()) => ord.toNat + 1 - jj.toNat)
                                      · fjump; tactic =>
                                          rename_i pkK _ hpkK hmK _ _
                                          exact ⟨Nat.le_refl 1, Nat.le_add_left 1 _, pkK,
                                            hpkK.trans hhrowL1, sep_cast hmK (by fperm)⟩
                                      · ftactic =>
                                        rename_i mjj ihjj hjj1 hjjLe hrowWs2 hhrowL2 hmjj; sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              exact dec_sub_n (Nat.lt_succ_of_le (by assumption))
                                                hord9
                                          · tactic =>
                                              have hjLt := Nat.lt_succ_of_le
                                                (by assumption : jj.toNat ≤ ord.toNat)
                                              have h := bv_inc_n hjLt hord9; rename_i pkJ _ hpkJ hmJ
                                              exact ⟨h ▸ Nat.le_add_left 1 _, inc_le h hjLt, pkJ,
                                                hpkJ.trans hhrowL2, sep_cast hmJ (by fperm)⟩
                                          · tactic => exact dec_sub hkkInc hkkLt
                                          · tactic =>
                                              exact ⟨hkkInc ▸ Nat.le_trans hkkGe (Nat.le_succ _),
                                                inc_le hkkInc hkkLt, hrowWs2, hhrowL2, hmjj⟩
                                  · fsteps_nogrp
                                    · tactic => exact ⟨Nat.le_refl _, Nat.le_of_lt (by assumption)⟩
                                    · tactic =>
                                        exact ⟨Nat.le_of_not_lt (by assumption), Nat.le_refl _⟩
                              · tactic => exact dec_sub hiInc hiLt
                              · tactic =>
                                rename_i pkW _ hpkW hmW
                                obtain ⟨fM2, hfM2L, hFJ⟩ := hFjoin hrowWs1 hhrowL1
                                refine ⟨inc_le hiInc hiLt, pkW, fM2, hpkW.trans hw1L,
                                  hfM2L.trans hf1L, ?_⟩
                                rw [← hFJ, hF0sp]
                                exact sep_cast hmW (by dsimp only [Rrow, hrowPtr, f0rowPtr]; fperm)
                      · fsteps_nogrp
                        · tactic => exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
                        · tactic =>
                            exact (bv_add_add1 hiMax (Nat.le_trans hmuLe (by decide))).trans
                              (Nat.min_eq_right (by assumption)).symm
                  · fsteps_nogrp
                    · tactic =>
                        rw [bv64_sub_small (Nat.le_of_lt (by assumption)),
                          ite_eq_left (by assumption)]
                    · tactic => rw [ite_eq_right (by assumption)]; exact h0
        · tactic => exact hJm i wW1 fM1 mi hw1L hf1L hmi

public theorem build_ar8_ms_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSmooth : Γ.Has "bwen_sc_ms_smooth_kernel" bwenScMsSmoothKernelSpec)
    (hExtrap : Γ.Has "bwen_sc_build_edge_extrap" bwenScBuildEdgeExtrapSpec)
    (hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec)
    (hAR : Γ.Has "bwen_sc_ar_levinson_durbin" bwenScArLevinsonDurbinSpec)
    (C : BuildCtx) {alpha : BitVec 64} {Jm : Tup Cont [[i64, i64, i64]]} {mem : Mem 64}
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q)
    (hJm : ∀ (iV filtMBV : BitVec 64) (m' : Mem 64), filtMBV.toNat ≤ 32 → filtMBV.toNat ≤ C.mc →
      (∀ mCap : Nat, C.mBV.toNat ≤ mCap → 2 * filtMBV.toNat ≤ 2 * mCap + 16) →
      BuildSplitState C m' → Jm.fst (iV, 1#64, filtMBV, ()) m') :
    wp Γ Q X (buildAr8MsSub C.scrPtr C.nBV alpha C.mBV C.degBV C.arQBV C.gridIn
      C.k012Ptr C.extPtr C.arAPtr C.arIvPtr C.sigEffPtr C.rnPtr C.wStackPtr
      C.fStackPtr C.maskPtr Jm) mem := by
  unfold buildAr8MsSub; have hnDef : C.n = C.nBV.toNat := rfl
  have hn1 := C.hn1; have hnMax := C.hnMax; have harQLe := C.harQLe; have harQLtN := arQ_lt_n C
  have hmLe := C.hmLe; unfold bwenMaxDim at hnMax
  rcases hSt with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  let Rbase : Mem 64 → Prop :=
    array64 C.probPtr C.pws ⋆ cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆
      array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆ array64 C.tmpNPtr tmpW ⋆
      array64 C.normsPtr normsW ⋆ array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW ⋆ C.R
  have hmAR : (array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆ array64 C.rnPtr rnW ⋆
      (array64 C.scrPtr smallW ⋆ array64 C.k012Ptr k012W ⋆ array64 C.extPtr extW ⋆
       array64 C.cfgPtr C.cws ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
       array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆ Rbase)) mem :=
    sep_cast hm (by dsimp only [Rbase]; fperm)
  have hmkSt : ∀ (sm k0 ex aa ai : List (BitVec 64)) (mF : Mem 64),
      sm.length = 1024 → k0.length = 256 → ex.length = 2304 → aa.length = 80 → ai.length = 16 →
      (array64 C.arAPtr aa ⋆ array64 C.arIvPtr ai ⋆ array64 C.rnPtr rnW ⋆
        array64 C.scrPtr sm ⋆ array64 C.k012Ptr k0 ⋆ array64 C.extPtr ex ⋆
        array64 C.cfgPtr C.cws ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
        array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆ Rbase) mF → BuildSplitState C mF :=
    fun sm k0 ex aa ai mF hsm hk0 hex haa hai hmF =>
      ⟨len', spc1Ws, sm, k0, ex, aa, ai, sxW, snW, sigW, maskW, rnW, wW, tmpW, normsW, fW, tailW,
        hspcL, hsm, hk0, hex, haa, hai, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        sep_cast hmF (by dsimp only [Rbase]; fperm)⟩
  refine call_ar_ld hAR (h9.symm ▸ harQLtN)
    (h3.symm ▸ Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.add_le_add_right harQLe 1)) (by decide))
    (h4.symm ▸ Nat.le_trans (Nat.add_le_add_right harQLe 1) (by decide)) hmAR
    fun ok araW' arivW' m1 haraL' harivL' hm1 => ?_
  have hara80 : araW'.length = 80 := haraL'.trans h3
  have hariv16 : arivW'.length = 16 := harivL'.trans h4
  cases ok
  · sym => fsteps; tactic =>
      exact buildSplitState_to_state
        (hmkSt smallW k012W extW araW' arivW' m1 h0 h1 h2 hara80 hariv16 (sep_cast hm1 (by fperm)))
  · sym =>
      fstep
      fjoin_same (fun (mu0 : BitVec 64) => mu0.toNat = min C.mBV.toNat 16)
      · ftactic =>
        rename_i mu0 hmu0; have hmu016 : mu0.toNat ≤ 16 := hmu0 ▸ Nat.min_le_right _ _
        have hmu0M : mu0.toNat ≤ C.mBV.toNat := hmu0 ▸ Nat.min_le_left _ _
        sym =>
          fjoin_same (fun (mu : BitVec 64) =>
            mu.toNat ≤ 16 ∧ mu.toNat ≤ C.mBV.toNat ∧ mu.toNat + C.arQBV.toNat ≤ 32)
          · ftactic =>
            rename_i mu hmu16 hmuM hmuQ
            refine call_ms_smooth hSmooth (ows := k012W) (sws := smallW)
              (R := array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
                array64 C.extPtr extW ⋆ array64 C.cfgPtr C.cws ⋆ array64 C.sigEffPtr sigW ⋆
                array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆ Rbase)
              (h1.symm ▸ Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmu16) 1)
                (by decide))
              (h0.symm ▸ by decide) (sep_cast hm1 (by fperm))
              fun okS k012W' smallW' m2 hk012L' hsmallL' hm2 => ?_
            have hk012_256 : k012W'.length = 256 := hk012L'.trans h1
            have hsm_1024 : smallW'.length = 1024 := hsmallL'.trans h0
            cases okS
            · sym => fsteps; tactic =>
                exact buildSplitState_to_state
                  (hmkSt smallW' k012W' extW araW' arivW' m2 hsm_1024 hk012_256 h2 hara80 hariv16
                    (sep_cast hm2 (by fperm)))
            · sym =>
              fstep; ftactic =>
                refine call_edge_extrap hExtrap C.hnMax C.hgridIn (ows := extW) (sws := smallW')
                  (R := array64 C.k012Ptr k012W' ⋆ array64 C.arAPtr araW' ⋆
                    array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆ array64 C.sigEffPtr sigW ⋆
                    array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆
                    Rbase)
                  (h2.symm ▸ by decide) (hsm_1024.symm ▸ by decide)
                  (sep_cast hm2 (by fperm)) fun okE extW' smallW'' m3 hextL' hsmallL'' hm3 => ?_
                have hext_2304 : extW'.length = 2304 := hextL'.trans h2
                have hsm2_1024 : smallW''.length = 1024 := hsmallL''.trans hsm_1024
                cases okE
                · sym => fsteps; tactic =>
                    exact buildSplitState_to_state
                      (hmkSt smallW'' k012W' extW' araW' arivW' m3 hsm2_1024 hk012_256 hext_2304
                        hara80 hariv16 (sep_cast hm3 (by fperm)))
                · have hfmEq : (mu + C.arQBV).toNat = mu.toNat + C.arQBV.toNat :=
                    bv64_add_small (Nat.lt_of_le_of_lt hmuQ (by decide))
                  have hw0Eq := bv64_two_mul_add1 (x := mu) (Nat.le_trans hmu16 (by decide))
                  have hwhEq := bv64_two_mul_add1 (x := mu + C.arQBV)
                    (hfmEq.symm ▸ Nat.le_trans hmuQ (by decide))
                  let filtMBV := mu + C.arQBV; let w0BV := (2 : BitVec 64) * mu + (1 : BitVec 64)
                  let whBV := (2 : BitVec 64) * filtMBV + (1 : BitVec 64)
                  have hfm32 : filtMBV.toNat ≤ 32 := hfmEq.symm ▸ hmuQ
                  have hfmMc : filtMBV.toNat ≤ C.mc :=
                    hfmEq.symm ▸ Nat.le_min.mpr ⟨hmuQ, Nat.add_le_add hmuM harQLe⟩
                  have hwhLe : whBV.toNat ≤ C.wMax :=
                    hwhEq.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hfmMc) 1
                  have hw0Le : w0BV.toNat ≤ whBV.toNat := by
                    dsimp only [w0BV, whBV, filtMBV]; rw [hw0Eq, hwhEq, hfmEq]
                    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 1
                  have hF2Bd : C.n * whBV.toNat + C.n * w0BV.toNat ≤ fW.length := by
                    rw [h13]; unfold BuildCtx.fLen
                    have h1a := Nat.mul_le_mul_left C.n hwhLe
                    have h1b := Nat.mul_le_mul_left C.n (Nat.le_trans hw0Le hwhLe)
                    have h3a : C.n * C.wMax + C.n * C.wMax ≤ 3 * C.n * C.wMax := by
                      rw [← Nat.two_mul, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
                    exact Nat.le_trans (Nat.add_le_add h1a h1b) h3a
                  have hwh65 : whBV.toNat ≤ 65 :=
                    hwhEq.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hfm32) 1
                  have hnwhEq : (C.nBV * whBV).toNat = C.n * whBV.toNat :=
                    bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul hnMax hwh65) (by decide))
                  let f0TmpPtr := C.fStackPtr + C.nBV * whBV * 8
                  have hf0Ptr : C.fStackPtr + BitVec.ofNat 64 (8 * (C.n * whBV.toNat)) =
                      f0TmpPtr := by dsimp only [f0TmpPtr]; rw [bv64_mul8_eq _ hnwhEq]
                  have hFsp := array64_slice_split C.fStackPtr fW (C.n * whBV.toNat)
                    (C.n * w0BV.toNat) hF2Bd
                  rw [hf0Ptr] at hFsp
                  let fMainW := fW.take (C.n * whBV.toNat)
                  let f0W0 := (fW.drop (C.n * whBV.toNat)).take (C.n * w0BV.toNat)
                  let fRestW := fW.drop (C.n * whBV.toNat + C.n * w0BV.toNat)
                  have hfMainL : fMainW.length = C.n * whBV.toNat :=
                    List.length_take_of_le (le_of_add_le_left hF2Bd)
                  have hf0L0 : f0W0.length = C.n * w0BV.toNat := len_drop_take hF2Bd
                  have hfRestL : fRestW.length = C.fLen - (C.n * whBV.toNat + C.n * w0BV.toNat) :=
                    by simp only [fRestW, List.length_drop, h13]
                  let Rcomp : Mem 64 → Prop := array64 C.fStackPtr fMainW ⋆ array64 (C.fStackPtr +
                        BitVec.ofNat 64 (8 * (C.n * whBV.toNat + C.n * w0BV.toNat))) fRestW ⋆
                      array64 C.scrPtr smallW'' ⋆ array64 C.cfgPtr C.cws ⋆
                      array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
                      array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
                      array64 C.wStackPtr wW ⋆ Rbase
                  have hmComp : (array64 f0TmpPtr f0W0 ⋆ array64 C.k012Ptr k012W' ⋆
                      array64 C.extPtr extW' ⋆ Rcomp) m3 := by
                    rw [hFsp] at hm3
                    exact sep_cast hm3 (by dsimp only [Rcomp, fMainW, f0W0, fRestW]; fperm)
                  sym =>
                    fsteps_nogrp; ftactic =>
                      refine call_compose_filter hComp C.hnMax
                        (hk012_256.symm ▸ Nat.le_trans
                          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmu16) 1) (by decide))
                        (hext_2304.symm ▸ by decide)
                        (by dsimp only; rw [hf0L0, hw0Eq, ← hnDef]; exact Nat.le_refl _) hmComp
                        fun okC f0W' m4 hf0L' hm4 => ?_
                      have hJoinF : ∀ (wW' fM' : List (BitVec 64)) (mF : Mem 64),
                          wW'.length = 3 * C.n → fM'.length = C.n * whBV.toNat →
                          (array64 C.fStackPtr fM' ⋆ array64 f0TmpPtr f0W' ⋆
                           array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆
                           array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
                           array64 C.wStackPtr wW' ⋆
                           (array64 (C.fStackPtr + BitVec.ofNat 64
                              (8 * (C.n * whBV.toNat + C.n * w0BV.toNat))) fRestW ⋆
                            array64 C.k012Ptr k012W' ⋆ array64 C.extPtr extW' ⋆
                            array64 C.scrPtr smallW'' ⋆ array64 C.cfgPtr C.cws ⋆
                            array64 C.rnPtr rnW ⋆ Rbase)) mF → BuildSplitState C mF := by
                        intro wW' fM' mF hw' hfM' hmF
                        have hFJ := array64_slice_join C.fStackPtr (off := C.n * whBV.toNat)
                          (len := C.n * w0BV.toNat) fM' f0W' fRestW hfM' (hf0L'.trans hf0L0)
                        rw [hf0Ptr] at hFJ
                        refine ⟨len', spc1Ws, smallW'', k012W', extW', araW', arivW', sxW, snW,
                          sigW, maskW, rnW, wW', tmpW, normsW, fM' ++ f0W' ++ fRestW, tailW, hspcL,
                          hsm2_1024, hk012_256, hext_2304, hara80, hariv16, h5, h6, h7, h8, h9, hw',
                          h11, h12, by
                            rw [List.length_append, List.length_append, hfM', hf0L', hf0L0, hfRestL]
                            exact Nat.add_sub_of_le (h13 ▸ hF2Bd),
                          h14, ?_⟩
                        rw [← hFJ]; exact sep_cast hmF (by dsimp only [Rbase]; fperm)
                      cases okC
                      · sym => fsteps; tactic =>
                          exact buildSplitState_to_state (hJoinF wW fMainW m4 h10 hfMainL
                            (sep_cast hm4 (by dsimp only [Rcomp]; fperm)))
                      · sym => fstep; tactic =>
                          exact build_ar8_ms_loop_wp C.hnMax harQLe hmu16 hfmEq hw0Eq hwhEq
                            hara80 hariv16 h7 h8
                            (h10.symm ▸ Nat.le_mul_of_pos_left C.n (by decide))
                            hfMainL (hf0L'.trans hf0L0)
                            (sep_cast hm4 (by dsimp only [Rcomp]; fperm))
                            fun iV wW' fM' mF hw' hfM' hmF =>
                              hJm iV filtMBV mF hfm32 hfmMc
                                (fun mCap hmC => hfmEq.symm ▸ Nat.mul_add 2 mu.toNat C.arQBV.toNat ▸
                                    Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_trans hmuM hmC))
                                      (Nat.mul_le_mul_left 2 harQLe))
                                (hJoinF wW' fM' mF (hw'.trans h10) (hfM'.trans hfMainL) hmF)
          · fsteps_nogrp
            · tactic => exact ⟨hmu016, hmu0M, by assumption⟩
      · fsteps_nogrp
        · tactic => exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
        · tactic => exact (Nat.min_eq_right (Nat.le_of_not_lt (by assumption))).symm

/-! ## 9. Branch 5: `MS_012` / `MS1_012` (`buildMs012Sub`) -/
private theorem pack_mdm_lo8 {mBV degBV isMs1 : BitVec 64} (hm : mBV.toNat ≤ 32) :
    ((mBV ||| (degBV <<< (8 : Nat)) ||| (isMs1 <<< (16 : Nat))) &&& 255#64).toNat =
      mBV.toNat := by
  have h1 : (mBV ||| (degBV <<< (8 : Nat)) ||| (isMs1 <<< (16 : Nat))) &&& 255#64 = mBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      bv64_mask8_bit i hi]
    by_cases h8 : i < 8
    · simp [h8, Nat.lt_trans h8 (by decide : 8 < 16)]
    · simp [h8, bv64_bit_zero_of_lt mBV 8 i hi (Nat.lt_of_le_of_lt hm (by decide))
        (Nat.le_of_not_lt h8)]
  exact congrArg BitVec.toNat h1
private theorem pack_n_and_m {nBV mBV : BitVec 64} (hn : nBV.toNat < 2 ^ 32) (hm : mBV.toNat ≤ 32) :
    ((nBV ||| (mBV <<< (32 : Nat))) &&& 0xFFFFFFFF#64).toNat = nBV.toNat ∧
    ((nBV ||| (mBV <<< (32 : Nat))) >>> 32#64).toNat = mBV.toNat := by
  have h1 : (nBV ||| (mBV <<< (32 : Nat))) &&& 0xFFFFFFFF#64 = nBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      bv64_mask32_bit i hi]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, bv64_bit_zero_of_lt nBV 32 i hi hn (Nat.le_of_not_lt h32)]
  have h2 : (nBV ||| (mBV <<< (32 : Nat))) >>> (32 : Nat) = mBV := by
    ext i hi; simp only [BitVec.getElem_ushiftRight]
    by_cases h32 : 32 + i < 64
    · rw [BitVec.getLsbD_eq_getElem h32]
      simp [BitVec.getElem_or, BitVec.getElem_shiftLeft,
        bv64_bit_zero_of_lt nBV 32 (32 + i) h32 hn (Nat.le_add_right 32 i),
        Nat.not_lt.mpr (Nat.le_add_right 32 i)]
    · have hfl : (nBV ||| (mBV <<< (32 : Nat))).getLsbD (32 + i) = false := by
        change (nBV ||| (mBV <<< (32 : Nat))).toNat.testBit (32 + i) = false
        exact nat_testBit_false_of_lt
          (Nat.lt_of_lt_of_le (BitVec.isLt _)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h32)))
      rw [hfl, bv64_bit_zero_of_lt mBV 32 i hi (Nat.lt_of_le_of_lt hm (by decide))
        (Nat.le_of_not_lt fun h => h32 (Nat.add_lt_add_left h 32))]
  exact ⟨congrArg BitVec.toNat h1, congrArg BitVec.toNat h2⟩
private theorem build_ms_post_blk_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (C : BuildCtx) {Jm : Tup Cont [[i64, i64, i64]]}
    {qw0 qw1 qw2 sb0 sb1 sb2 : BitVec 64} {mem : Mem 64}
    (hSt : BuildSplitState C mem)
    (hJm : ∀ (iV : BitVec 64) (m' : Mem 64), BuildSplitState C m' →
      Jm.fst (iV, 3#64, C.mBV, ()) m') :
    wp Γ Q X (buildMsPostBlkSub C.nBV C.mBV C.wStackPtr C.maskPtr Jm
      qw0 qw1 qw2 sb0 sb1 sb2) mem := by
  unfold buildMsPostBlkSub
  have hnDef : C.n = C.nBV.toNat := rfl; have hnMax := C.hnMax; unfold bwenMaxDim at hnMax
  obtain ⟨len', spc1Ws, sigW, maskW, rnW, wW, tmpW, normsW, fW, F, hspcL, h7, h8, h9, h10, h11,
    h12, h13, hm, hBack⟩ := hSt.focus_core
  let Rloc : Mem 64 → Prop := array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
    cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆ array64 C.sigEffPtr sigW ⋆
    array64 C.rnPtr rnW ⋆ array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆
    array64 C.fStackPtr fW ⋆ F
  have hm0 : (array64 C.wStackPtr wW ⋆ array64 C.maskPtr maskW ⋆ Rloc) mem :=
    sep_cast hm (by dsimp only [Rloc]; fperm)
  clear hm
  sym =>
    fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
    · fsteps_nogrp
      floop_inv (inv := fun (i, ()) mi => i.toNat ≤ C.n ∧
          ∃ wW1 : List (BitVec 64), wW1.length = 3 * C.n ∧
            (array64 C.wStackPtr wW1 ⋆ array64 C.maskPtr maskW ⋆ Rloc) mi)
        (μ := fun (i, ()) => C.n - i.toNat)
      · fjump; tactic => exact ⟨Nat.zero_le _, wW, h10, hm0⟩
      · ftactic =>
        rename_i mi ihi hiLe wW1 hw1L hmi
        sym =>
          fsteps_nogrp
          · tactic => exact dec_sub_n (by assumption) hnMax
          · tactic =>
            rename_i pkW _ hpkW hmW
            refine ⟨inc_le_n (by assumption) hnMax, pkW, ?_, sep_cast hmW (by fperm)⟩
            first
            | exact hpkW.trans hw1L
            | exact hpkW.trans (Eq.trans (by assumption) hw1L)
            | exact hpkW.trans (Eq.trans (by assumption) (Eq.trans (by assumption) hw1L))
          · tactic =>
            exact hJm i mi (hBack len' spc1Ws sigW maskW rnW wW1 tmpW normsW fW mi hspcL h7 h8 h9
              hw1L h11 h12 h13 (sep_cast hmi (by dsimp only [Rloc]; fperm)))
    · fsteps_nogrp; all_goals tactic => trivial
private theorem build_ms_blk_post_c_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {mBV sxPtr snPtr normsPtr LBV snMax : BitVec 64}
    {Jblk : Tup Cont [[i64, i64, f64, f64, f64, f64, f64, f64, i64]]}
    {qw0 qw1 qw2 sb0 sb1 sb2 blk kerPtr ns iEnd : BitVec 64}
    {sxW snW normsW kerW : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hL : LBV.toNat ≤ 65) (hblkLt : blk.toNat < 3)
    (hns1 : 1 ≤ ns.toNat) (hnsLe : ns.toNat ≤ normsW.length) (hnsMax : ns.toNat ≤ bwenMaxDim)
    (hsxL : sxW.length = 32) (hsnL : snW.length = 384) (hkerL : kerW.length = LBV.toNat)
    (hm : (array64 normsPtr normsW ⋆ array64 kerPtr kerW ⋆ array64 sxPtr sxW ⋆
      array64 snPtr snW ⋆ R) mem)
    (hJblk : ∀ (kfV q0 q1 q2 s0 s1 s2 blk' : BitVec 64) (normsW' : List (BitVec 64)) (m' : Mem 64),
      blk'.toNat = blk.toNat + 1 → normsW'.length = normsW.length →
      (array64 normsPtr normsW' ⋆ array64 kerPtr kerW ⋆ array64 sxPtr sxW ⋆
        array64 snPtr snW ⋆ R) m' →
      Jblk.fst (iEnd, kfV, q0, q1, q2, s0, s1, s2, blk', ()) m') :
    wp Γ Q X (buildMsBlkPostCSub mBV sxPtr snPtr normsPtr LBV snMax Jblk
      qw0 qw1 qw2 sb0 sb1 sb2 blk kerPtr ns iEnd) mem := by
  unfold buildMsBlkPostCSub
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  refine call_sort_f64_prefix hSort hnsMax hnsLe (sep_cast hm (by fperm))
    fun normsW' m1 hnormL' hm1 => ?_
  have hm1Flat : (array64 normsPtr normsW' ⋆ array64 kerPtr kerW ⋆ array64 sxPtr sxW ⋆
      array64 snPtr snW ⋆ R) m1 := sep_cast hm1 (by fperm)
  clear hm1
  have hmid : (ns >>> (1 : Nat)).toNat = ns.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnsNe0 : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
  have hblkInc := bv_inc_n hblkLt (by decide)
  sym =>
    fjoin_same (fun (_ : BitVec 64) => True)
    · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
      · fsteps_nogrp
        floop_inv (inv := fun (kf, _, _, ()) mkf => mkf = m1 ∧ kf.toNat ≤ 32)
          (μ := fun (kf, _, _, ()) => 32 - kf.toNat)
        · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
        · ftactic =>
          rename_i ihkf hkfLe; sym =>
            fsteps_nogrp
            · ftactic =>
              have hkfLt : kf.toNat < 32 := by assumption
              have hkfInc := bv_inc_n hkfLt (by decide)
              sym =>
                fsteps_nogrp
                floop_inv (inv := fun (_, t, ()) mt => mt = m1 ∧ t.toNat ≤ LBV.toNat)
                  (μ := fun (_, t, ()) => LBV.toNat - t.toNat)
                · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                · ftactic =>
                  rename_i iht htLe; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have htLt : t.toNat < LBV.toNat := by assumption
                      have htInc := bv_inc_n htLt (Nat.le_trans hL (by decide))
                      sym =>
                        fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                        · fcall hSinCos; fsteps_nogrp
                          · tactic => exact dec_sub htInc htLt
                          · tactic => exact ⟨rfl, inc_le htInc htLt⟩
                        · fsteps_nogrp; all_goals tactic => trivial
                    · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                      · fsteps_nogrp
                        · tactic => exact dec_sub hkfInc hkfLt
                        · tactic => exact ⟨rfl, inc_le hkfInc hkfLt⟩
                      · fsteps_nogrp; all_goals tactic => trivial
            · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
              · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                · fsteps_nogrp
                  fjoin_same (fun (_ : Tup Val [f64, f64, f64, f64, f64, f64]) => True)
                  · fsteps_nogrp; tactic =>
                      exact hJblk kf _ _ _ _ _ _ (blk + 1) normsW' m1 hblkInc hnormL' hm1Flat
                  · fsteps; all_goals tactic => trivial
                · fsteps_nogrp; all_goals tactic => trivial
              · fsteps_nogrp; all_goals tactic => trivial
      · fsteps_nogrp; all_goals tactic => trivial
    · fsteps_nogrp
      · tactic => trivial
      · ftactic =>
        have hodd : (ns &&& (1 : BitVec 64)).toNat ≠ 1 :=
          fun heq => absurd (BitVec.eq_of_toNat_eq heq) (by assumption)
        rw [BitVec.toNat_and, h1, Nat.and_one_is_mod] at hodd
        have hmod0 : ns.toNat % 2 = 0 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
            (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hodd)) (Nat.zero_le _)
        have hdivPos : 1 ≤ ns.toNat / 2 := Nat.pos_of_ne_zero fun h0 => Nat.ne_of_gt hns1
            (by rw [← Nat.div_add_mod ns.toNat 2, h0, hmod0])
        have hsub : (ns >>> (1 : Nat) - (1 : BitVec 64)).toNat = ns.toNat / 2 - 1 := by
          rw [bv64_sub_small (hmid.symm ▸ hdivPos), hmid, h1]
        sym => fsteps_nogrp; tactic => trivial
private theorem build_ms_blk_c_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {nBV pBV mBV xInPtr sxPtr snPtr normsPtr maskPtr LBV snMax : BitVec 64}
    {Jblk : Tup Cont [[i64, i64, f64, f64, f64, f64, f64, f64, i64]]}
    {qw0 qw1 qw2 sb0 sb1 sb2 blk kerPtr fkPtr wkPtr iEnd : BitVec 64}
    {xWs sxW snW normsW maskW kerW fkW wkW : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (_hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpMax : pBV.toNat ≤ bwenMaxDim)
    (hmLe : mBV.toNat ≤ 32) (hLEq : LBV.toNat = 2 * mBV.toNat + 1) (hblkLt : blk.toNat < 3)
    (hxL : xWs.length = nBV.toNat * pBV.toNat) (hsxL : sxW.length = 32) (hsnL : snW.length = 384)
    (hnW0L : normsW.length = 2 * pBV.toNat) (hmaskL : maskW.length = nBV.toNat)
    (hkerL : kerW.length = LBV.toNat) (hfkL : fkW.length = nBV.toNat * LBV.toNat)
    (hwkL : wkW.length = nBV.toNat)
    (hm : (array64 normsPtr normsW ⋆ array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆
      array64 maskPtr maskW ⋆ array64 xInPtr xWs ⋆ array64 kerPtr kerW ⋆
      array64 sxPtr sxW ⋆ array64 snPtr snW ⋆ R) mem)
    (hJblk : ∀ (iV kfV q0 q1 q2 s0 s1 s2 blk' : BitVec 64) (nW' : List (BitVec 64)) (m' : Mem 64),
      blk'.toNat = blk.toNat + 1 → nW'.length = 2 * pBV.toNat →
      (array64 normsPtr nW' ⋆ array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆
        array64 maskPtr maskW ⋆ array64 xInPtr xWs ⋆ array64 kerPtr kerW ⋆
        array64 sxPtr sxW ⋆ array64 snPtr snW ⋆ R) m' →
      Jblk.fst (iV, kfV, q0, q1, q2, s0, s1, s2, blk', ()) m') :
    wp Γ Q X (buildMsBlkCLoopSub nBV pBV mBV xInPtr sxPtr snPtr normsPtr maskPtr LBV snMax Jblk
      qw0 qw1 qw2 sb0 sb1 sb2 blk kerPtr fkPtr wkPtr iEnd) mem := by
  unfold buildMsBlkCLoopSub; have hnM := hnMax; have hpM := hpMax; unfold bwenMaxDim at hnM hpM
  have hL65 : LBV.toNat ≤ 65 := hLEq.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe) 1
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  sym =>
    fjoin_same (fun (ns : BitVec 64) => ns.toNat = min pBV.toNat 32)
    · ftactic =>
      rename_i ns hns
      have hns1 : 1 ≤ ns.toNat := hns.symm ▸ Nat.le_min.mpr ⟨hp1, by decide⟩
      have hnsLeP : ns.toNat ≤ pBV.toNat := hns ▸ Nat.min_le_left _ _
      have hns32 : ns.toNat ≤ 32 := hns ▸ Nat.min_le_right _ _
      have hnsNe : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
      sym =>
        fsteps_nogrp
        fjoin_same (fun (st : BitVec 64) =>
          st.toNat = if ns.toNat < pBV.toNat then pBV.toNat / ns.toNat else 1)
        · ftactic =>
          rename_i st hst; sym =>
            fsteps_nogrp
            floop_inv (inv := fun (_, c, ()) mc => c.toNat ≤ ns.toNat ∧
                ∃ nW1 : List (BitVec 64), nW1.length = 2 * pBV.toNat ∧
                  (array64 normsPtr nW1 ⋆ array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆
                    array64 maskPtr maskW ⋆ array64 xInPtr xWs ⋆
                    (array64 kerPtr kerW ⋆ array64 sxPtr sxW ⋆ array64 snPtr snW ⋆ R)) mc)
              (μ := fun (_, c, ()) => ns.toNat - c.toNat)
            · fjump; tactic =>
                exact ⟨Nat.zero_le _, normsW, hnW0L, sep_cast hm (by fperm)⟩
            · ftactic =>
              rename_i mc ihc hcLe nW1 hnW1L hmc; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hcLt : c.toNat < ns.toNat := by assumption
                  have hcInc := bv_inc_n hcLt (Nat.le_trans hns32 (by decide))
                  have hcolLt := stride_col_lt hns1 hnsLeP hst hcLt
                  obtain ⟨xjWs, Fx, hxjL, hXsp⟩ := array64_col_focus (base := xInPtr) (xs := xWs)
                    (cBV := c) (stBV := st) (nBV := nBV) hcolLt rfl hpMax hnMax
                    (hxL.symm ▸ Nat.le_refl _)
                  let xjPtr := xInPtr + c * st * nBV * 8
                  let Rc : Mem 64 → Prop :=
                    Fx ⋆ (array64 kerPtr kerW ⋆ array64 sxPtr sxW ⋆ array64 snPtr snW ⋆ R)
                  have hmc' : (array64 normsPtr nW1 ⋆ array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆
                      array64 maskPtr maskW ⋆ array64 xjPtr xjWs ⋆ Rc) mc := by
                    rw [hXsp] at hmc; exact sep_cast hmc (by dsimp only [Rc, xjPtr]; fperm)
                  clear hmc; sym =>
                    fsteps_nogrp
                    floop_inv (inv := fun (i2, _, ()) mi2 => mi2 = mc ∧ i2.toNat ≤ nBV.toNat)
                      (μ := fun (i2, _, ()) => nBV.toNat - i2.toNat)
                    · fjump; tactic => exact ⟨rfl, Nat.zero_le _⟩
                    · ftactic =>
                      rename_i ihi2 hi2Le; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hi2Lt : i2.toNat < nBV.toNat := by assumption
                          have hi2Max : i2.toNat ≤ 1048576 := Nat.le_trans (Nat.le_of_lt hi2Lt) hnM
                          have hi2Inc := bv_inc_n hi2Lt hnM
                          have hi2Bd := Nat.mul_le_mul hi2Max hL65
                          obtain ⟨rowWs, Fr, hrowL, hRfk, _⟩ := array64_row_focus (base := fkPtr)
                            (xs := fkW) (iBV := i2) (wBV := LBV) (n := nBV.toNat) (w := LBV.toNat)
                            hi2Lt rfl (Nat.lt_of_le_of_lt hi2Bd (by decide))
                            (hfkL.symm ▸ Nat.le_refl _)
                          let rowPtr := fkPtr + i2 * LBV * 8
                          have hmcR : (array64 rowPtr rowWs ⋆ array64 xjPtr xjWs ⋆
                              array64 wkPtr wkW ⋆ array64 maskPtr maskW ⋆
                              array64 normsPtr nW1 ⋆ (Fr ⋆ Rc)) mc := by
                            rw [hRfk] at hmc'; exact sep_cast hmc' (by dsimp only [rowPtr]; fperm)
                          clear hmc'; sym =>
                            fjoin_same (fun (j0 : BitVec 64) =>
                              j0.toNat = if mBV.toNat < i2.toNat then i2.toNat - mBV.toNat else 0)
                            · ftactic =>
                              rename_i j0 hj0; sym =>
                                fsteps_nogrp
                                fjoin_same (fun (j1 : BitVec 64) =>
                                  j1.toNat = min nBV.toNat (i2.toNat + mBV.toNat + 1))
                                · ftactic =>
                                  rename_i j1 hj1
                                  have hj0Lo : i2.toNat ≤ j0.toNat + mBV.toNat := ite_sub_add_ge hj0
                                  have hj0Le1 : j0.toNat ≤ j1.toNat := ite_sub_le_min hj0 hj1 hi2Lt
                                  have hj1N : j1.toNat ≤ nBV.toNat := hj1 ▸ Nat.min_le_left _ _
                                  have hj1IM : j1.toNat ≤ i2.toNat + mBV.toNat + 1 :=
                                    hj1 ▸ Nat.min_le_right _ _
                                  sym =>
                                    fsteps_nogrp
                                    floop_inv (inv := fun (_, cc, ()) mcc =>
                                        mcc = mc ∧ j0.toNat ≤ cc.toNat ∧ cc.toNat ≤ j1.toNat)
                                      (μ := fun (_, cc, ()) => j1.toNat - cc.toNat)
                                    · fjump; tactic => exact ⟨rfl, Nat.le_refl _, hj0Le1⟩
                                    · ftactic =>
                                      rename_i ihcc hccGe hccLe; sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                          exact dec_sub_n (by assumption) (Nat.le_trans hj1N hnM)
                                        · tactic =>
                                          have hccLt : cc.toNat < j1.toNat := by assumption
                                          have hccInc := bv_inc_n hccLt (Nat.le_trans hj1N hnM)
                                          exact ⟨rfl, hccInc ▸ Nat.le_trans hccGe (Nat.le_succ _),
                                            inc_le hccInc hccLt⟩
                                        · tactic => exact dec_sub hi2Inc hi2Lt
                                        · tactic => exact ⟨rfl, inc_le hi2Inc hi2Lt⟩
                                · fsteps_nogrp
                                  · tactic =>
                                      exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
                                  · tactic =>
                                      exact (bv_add_add1 hi2Max (Nat.le_trans hmLe
                                        (by decide))).trans (Nat.min_eq_right (by assumption)).symm
                            · fsteps_nogrp
                              · tactic =>
                                  rw [bv64_sub_small (Nat.le_of_lt (by assumption)),
                                    ite_eq_left (by assumption)]
                              · tactic => rw [ite_eq_right (by assumption)]; rfl
                        · tactic => exact dec_sub hcInc hcLt
                        · tactic =>
                          rename_i pkN _ hpkN hmN
                          refine ⟨inc_le hcInc hcLt, pkN, hpkN.trans hnW1L, ?_⟩
                          rw [hXsp]; exact sep_cast hmN (by dsimp only [Rc, xjPtr]; fperm)
                · ftactic =>
                  exact build_ms_blk_post_c_wp hSinCos hSort (normsW := nW1)
                    (R := array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆ array64 maskPtr maskW ⋆
                      array64 xInPtr xWs ⋆ R) hL65 hblkLt hns1
                    (hnW1L.symm ▸ Nat.le_trans hnsLeP (Nat.le_mul_of_pos_left _ (by decide)))
                    (Nat.le_trans hnsLeP hpMax) hsxL hsnL hkerL
                    (sep_cast hmc (by fperm))
                    fun kfV q0 q1 q2 s0 s1 s2 blk' nW' mF hblk' hnW' hmF =>
                      hJblk _ kfV q0 q1 q2 s0 s1 s2 blk' nW' mF hblk' (hnW'.trans hnW1L)
                        (sep_cast hmF (by fperm))
        · fsteps_nogrp
          · tactic => rw [BitVec.toNat_udiv, ite_eq_left (by assumption)]
          · tactic => rw [ite_eq_right (by assumption)]; exact h1
    · fsteps_nogrp
      · tactic => exact (Nat.min_eq_left (Nat.le_of_lt (by assumption))).symm
      · tactic => exact (Nat.min_eq_right (Nat.le_of_not_lt (by assumption))).symm
private theorem build_ms_blk_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    (hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec)
    (hCVar : Γ.Has "bwen_sc_colored_var_banded" bwenScColoredVarBandedSpec)
    (C : BuildCtx) {LBV snMax : BitVec 64}
    {Jblk : Tup Cont [[i64, i64, f64, f64, f64, f64, f64, f64, i64]]}
    {qw0 qw1 qw2 sb0 sb1 sb2 blk : BitVec 64} {mem : Mem 64}
    (hLEq : LBV.toNat = 2 * C.mBV.toNat + 1) (hblkLt : blk.toNat < 3)
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q)
    (hJblk : ∀ (iV kfV q0 q1 q2 s0 s1 s2 blk' : BitVec 64) (m' : Mem 64),
      blk'.toNat = blk.toNat + 1 → BuildSplitState C m' →
      Jblk.fst (iV, kfV, q0, q1, q2, s0, s1, s2, blk', ()) m') :
    wp Γ Q X (buildMsBlkBodySub C.scrPtr C.nBV C.pBV C.mBV C.xInPtr C.k012Ptr C.extPtr
      C.sxPtr C.snPtr C.sigEffPtr C.rnPtr C.wStackPtr C.normsPtr C.fStackPtr C.maskPtr
      LBV snMax Jblk qw0 qw1 qw2 sb0 sb1 sb2 blk) mem := by
  unfold buildMsBlkBodySub; have hnDef : C.n = C.nBV.toNat := rfl
  have hpDef : C.p = C.pBV.toNat := rfl
  have hn1 := C.hn1; have hnMax := C.hnMax; have hp1 := C.hp1; have hpMax := C.hpMax
  have hmLe := C.hmLe; unfold bwenMaxDim at hnMax hpMax
  rcases hSt with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  have hL65 : LBV.toNat ≤ 65 := hLEq.symm ▸ Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe) 1
  have hLMax : LBV.toNat ≤ C.wMax := by
    unfold BuildCtx.wMax BuildCtx.mc
    exact hLEq.symm ▸ Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.le_min.mpr ⟨hmLe, Nat.le_add_right _ _⟩)) 1
  have hnLBd : C.n * LBV.toNat ≤ 1048576 * 65 := Nat.mul_le_mul hnMax hL65
  have hblk2 : blk.toNat ≤ 2 := Nat.le_of_lt_succ hblkLt; have hblkLBd := Nat.mul_le_mul hblk2 hL65
  have hnL : (C.nBV * LBV).toNat = C.n * LBV.toNat :=
    bv64_mul_small (Nat.lt_of_le_of_lt hnLBd (by decide))
  have hblknLBd := Nat.mul_le_mul hblk2 hnLBd; have hblknBd := Nat.mul_le_mul hblk2 hnMax
  have hFkLe : 3 * (C.n * LBV.toNat) ≤ fW.length := by
    rw [h13]; unfold BuildCtx.fLen; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left C.n hLMax)
  obtain ⟨kerW, Fk, hkerL, hKsp, _⟩ :=
    array64_row_focus (base := C.k012Ptr) (xs := k012W) (iBV := blk) (wBV := LBV)
      (n := 3) (w := LBV.toNat) hblkLt rfl (Nat.lt_of_le_of_lt hblkLBd (by decide))
      (h1'.symm ▸ Nat.le_trans (Nat.mul_le_mul_left 3 hL65) (by decide))
  obtain ⟨fkW0, Ff, hfkL0, hFsp, hFjoin⟩ :=
    array64_row_focus (base := C.fStackPtr) (xs := fW) (iBV := blk) (wBV := C.nBV * LBV)
      (n := 3) (w := C.n * LBV.toNat) hblkLt hnL (Nat.lt_of_le_of_lt hblknLBd (by decide)) hFkLe
  obtain ⟨wkW0, Fw, hwkL0, hWsp, hWjoin⟩ :=
    array64_row_focus (base := C.wStackPtr) (xs := wW) (iBV := blk) (wBV := C.nBV)
      (n := 3) (w := C.n) hblkLt rfl (Nat.lt_of_le_of_lt hblknBd (by decide))
      (h10.symm ▸ Nat.le_refl _)
  let kerPtr := C.k012Ptr + blk * LBV * 8; let fkPtr := C.fStackPtr + blk * (C.nBV * LBV) * 8
  let wkPtr := C.wStackPtr + blk * C.nBV * 8
  have hpLen8 : 8 + C.n * C.p ≤ C.pws.length := le_of_add_le_left C.hpLen
  have hPsp := array64_slice_split C.probPtr C.pws 8 (C.n * C.p) hpLen8
  rw [← C.hxInPtr] at hPsp
  let xWs := (C.pws.drop 8).take (C.n * C.p)
  have hxL : xWs.length = C.n * C.p := len_drop_take hpLen8
  let Rrest : Mem 64 → Prop := array64 C.probPtr (C.pws.take 8) ⋆
      array64 (C.probPtr + BitVec.ofNat 64 (8 * (8 + C.n * C.p))) (C.pws.drop (8 + C.n * C.p)) ⋆
      array64 C.cfgPtr C.cws ⋆ cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆
      Fk ⋆ array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆ array64 C.tmpNPtr tmpW ⋆
      Fw ⋆ Ff ⋆ array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW ⋆ C.R
  have hRejoin : ∀ (smW' fkW' wkW' nW' : List (BitVec 64)) (mF : Mem 64),
      smW'.length = 1024 → fkW'.length = C.n * LBV.toNat → wkW'.length = C.n →
      nW'.length = 2 * C.p →
      (array64 C.scrPtr smW' ⋆ array64 fkPtr fkW' ⋆ array64 wkPtr wkW' ⋆
        array64 C.normsPtr nW' ⋆ array64 kerPtr kerW ⋆ array64 C.extPtr extW ⋆
        array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆ array64 C.sigEffPtr sigW ⋆
        array64 C.maskPtr maskW ⋆ array64 C.rnPtr rnW ⋆ array64 C.xInPtr xWs ⋆ Rrest) mF →
      BuildSplitState C mF := by
    intro smW' fkW' wkW' nW' mF hsm' hfk' hwk' hn' hmF
    obtain ⟨fW', hfW'L, hFJ⟩ := hFjoin fkW' hfk'
    obtain ⟨wW', hwW'L, hWJ⟩ := hWjoin wkW' hwk'
    refine ⟨len', spc1Ws, smW', k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
      wW', tmpW, nW', fW', tailW, hspcL, hsm', h1', h2, h3, h4, h5, h6, h7, h8, h9,
      hwW'L.trans h10, h11, hn', hfW'L.trans h13, h14, ?_⟩
    rw [← hFJ, ← hWJ, hKsp, hPsp]
    exact sep_cast hmF (by dsimp only [Rrest, kerPtr, fkPtr, wkPtr, xWs]; fperm)
  have hmComp : (array64 fkPtr fkW0 ⋆ array64 kerPtr kerW ⋆ array64 C.extPtr extW ⋆
      (array64 C.scrPtr smallW ⋆ array64 wkPtr wkW0 ⋆ array64 C.normsPtr normsW ⋆
       array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆ array64 C.sigEffPtr sigW ⋆
       array64 C.maskPtr maskW ⋆ array64 C.rnPtr rnW ⋆ array64 C.xInPtr xWs ⋆ Rrest)) mem := by
    rw [hKsp, hFsp, hWsp, hPsp] at hm
    exact sep_cast hm (by dsimp only [Rrest, kerPtr, fkPtr, wkPtr, xWs]; fperm)
  clear hm
  sym =>
    fsteps_nogrp; ftactic =>
      refine call_compose_filter hComp C.hnMax (by rw [hkerL, hLEq]; exact Nat.le_refl _)
        (h2.symm ▸ by decide) (by rw [hfkL0, hLEq, ← hnDef]; exact Nat.le_refl _) hmComp
        fun okC fkW' m1 hfkL' hm1 => ?_
      have hfk'L : fkW'.length = C.n * LBV.toNat := hfkL'.trans hfkL0
      cases okC
      · sym => fsteps; tactic =>
          exact buildSplitState_to_state
            (hRejoin smallW fkW' wkW0 normsW m1 h0 hfk'L hwkL0 h12 (sep_cast hm1 (by fperm)))
      · have hpk := pack_n_and_m (nBV := C.nBV) (mBV := C.mBV)
          (Nat.lt_of_le_of_lt hnMax (by decide)) hmLe
        sym =>
          fsteps_nogrp; ftactic =>
            refine call_colored_var hCVar C.hnMax hpk.1 hpk.2 (fws := fkW') (sws := sigW)
              (rws := rnW) (vws := wkW0) (tws := smallW)
              (R := array64 kerPtr kerW ⋆ array64 C.extPtr extW ⋆ array64 C.normsPtr normsW ⋆
                array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆ array64 C.maskPtr maskW ⋆
                array64 C.xInPtr xWs ⋆ Rrest)
              (by rw [hfk'L, hLEq, ← hnDef]; exact Nat.le_refl _)
              (by rw [h7]; exact Nat.le_refl _) (by rw [h9]; exact Nat.le_refl _)
              (by rw [hwkL0]; exact Nat.le_refl _)
              (h0.symm ▸ Nat.le_trans (hLEq ▸ hL65) (by decide)) (sep_cast hm1 (by fperm))
              fun okV wkW' smW' m2 hwkL' hsmL' hm2 => ?_
            have hsm'L : smW'.length = 1024 := hsmL'.trans h0
            have hwk'L : wkW'.length = C.n := hwkL'.trans hwkL0
            cases okV
            · sym => fsteps; tactic =>
                exact buildSplitState_to_state
                  (hRejoin smW' fkW' wkW' normsW m2 hsm'L hfk'L hwk'L h12 (sep_cast hm2 (by fperm)))
            · let Rinv : Mem 64 → Prop := array64 C.scrPtr smW' ⋆ array64 C.sigEffPtr sigW ⋆
                array64 C.rnPtr rnW ⋆ array64 C.extPtr extW ⋆ Rrest
              let Rpost : Mem 64 → Prop := array64 fkPtr fkW' ⋆ array64 C.normsPtr normsW ⋆
                array64 kerPtr kerW ⋆ array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆
                array64 C.maskPtr maskW ⋆ array64 C.xInPtr xWs ⋆ Rinv
              have hm2L : (array64 wkPtr wkW' ⋆ Rpost) m2 :=
                sep_cast hm2 (by dsimp only [Rpost, Rinv]; fperm)
              clear hm2
              sym =>
                fsteps_nogrp
                floop_inv (inv := fun (i, ()) mi => i.toNat ≤ C.n ∧
                    ∃ wkW1 : List (BitVec 64), wkW1.length = C.n ∧ (array64 wkPtr wkW1 ⋆ Rpost) mi)
                  (μ := fun (i, ()) => C.n - i.toNat)
                · fjump; tactic => exact ⟨Nat.zero_le _, wkW', hwk'L, hm2L⟩
                · ftactic =>
                  rename_i mi ihi hiLe wkW1 hwk1L hmi
                  sym =>
                    fsteps_nogrp
                    · tactic => exact dec_sub_n (by assumption) hnMax
                    · tactic =>
                      rename_i pkW _ hpkW hmW
                      exact ⟨inc_le_n (by assumption) hnMax, pkW, hpkW.trans hwk1L,
                        sep_cast hmW (by fperm)⟩
                    · tactic =>
                      exact build_ms_blk_c_loop_wp hSinCos hSort (R := Rinv) hn1 C.hnMax
                        hp1 C.hpMax hmLe hLEq hblkLt hxL h5 h6 h12 h8 hkerL hfk'L hwk1L
                        (sep_cast hmi (by dsimp only [Rpost]; fperm))
                        fun iV kfV q0 q1 q2 s0 s1 s2 blk' nW' mF hblk' hnW' hmF =>
                          hJblk iV kfV q0 q1 q2 s0 s1 s2 blk' mF hblk'
                            (hRejoin smW' fkW' wkW1 nW' mF hsm'L hfk'L hwk1L hnW'
                              (sep_cast hmF (by dsimp only [Rinv]; fperm)))
private theorem build_ms_blk_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    (hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec)
    (hCVar : Γ.Has "bwen_sc_colored_var_banded" bwenScColoredVarBandedSpec)
    (C : BuildCtx) {iDead LBV snMax kfDead : BitVec 64} {Jm : Tup Cont [[i64, i64, i64]]}
    {mem : Mem 64} (hLEq : LBV.toNat = 2 * C.mBV.toNat + 1)
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q)
    (hJm : ∀ (iV : BitVec 64) (m' : Mem 64), BuildSplitState C m' →
      Jm.fst (iV, 3#64, C.mBV, ()) m') :
    wp Γ Q X (buildMsBlkLoopSub C.scrPtr C.nBV C.pBV C.mBV C.xInPtr C.k012Ptr C.extPtr
      C.sxPtr C.snPtr C.sigEffPtr C.rnPtr C.wStackPtr C.normsPtr C.fStackPtr iDead C.maskPtr
      Jm LBV snMax kfDead) mem := by
  unfold buildMsBlkLoopSub
  sym =>
    floop_inv (inv := fun (_, _, _, _, _, _, _, _, blk, ()) mb =>
        blk.toNat ≤ 3 ∧ BuildSplitState C mb)
      (μ := fun (_, _, _, _, _, _, _, _, blk, ()) => 3 - blk.toNat)
    · fjump; tactic => exact ⟨Nat.zero_le _, hSt⟩
    · ftactic =>
      rename_i mb ihb hblkLe hStB; sym =>
        fstep; fstep
        · ftactic =>
          have hblkLt : blk.toNat < 3 := by assumption
          exact build_ms_blk_body_wp hSinCos hSort hComp hCVar C hLEq hblkLt hStB hQ
            fun iV kfV q0 q1 q2 s0 s1 s2 blk' mF hblk' hStF =>
              ihb (iV, kfV, q0, q1, q2, s0, s1, s2, blk', ()) mF
                (hblk'.symm ▸ Nat.sub_lt_sub_left hblkLt (Nat.lt_succ_self _))
                ⟨hblk'.symm ▸ hblkLt, hStF⟩
        · tactic => exact build_ms_post_blk_wp C hStB hJm

public theorem build_ms012_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    (hDeriv : Γ.Has "bwen_sc_ms_deriv_kernels" bwenScMsDerivKernelsSpec)
    (hExtrap : Γ.Has "bwen_sc_build_edge_extrap" bwenScBuildEdgeExtrapSpec)
    (hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec)
    (hCVar : Γ.Has "bwen_sc_colored_var_banded" bwenScColoredVarBandedSpec)
    (C : BuildCtx) {alpha iDead effMode : BitVec 64} {Jm : Tup Cont [[i64, i64, i64]]}
    {mem : Mem 64} (hSt : BuildSplitState C mem) (hQ : BuildPost C Q)
    (hJm : ∀ (iV : BitVec 64) (m' : Mem 64), BuildSplitState C m' →
      Jm.fst (iV, 3#64, C.mBV, ()) m') :
    wp Γ Q X (buildMs012Sub C.scrPtr C.nBV C.pBV alpha C.mBV C.degBV C.gridIn C.xInPtr
      C.k012Ptr C.extPtr C.sxPtr C.snPtr C.sigEffPtr C.rnPtr C.wStackPtr C.normsPtr
      C.fStackPtr iDead C.maskPtr effMode Jm) mem := by
  unfold buildMs012Sub; have hnDef : C.n = C.nBV.toNat := rfl
  have hn1 := C.hn1; have hnMax := C.hnMax; have hmLe := C.hmLe; unfold bwenMaxDim at hnMax
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  sym =>
    fjoin_same (fun (isMs1 : BitVec 64) => True)
    · ftactic =>
      rename_i isMs1 _
      rcases hSt with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW,
        rnW, wW, tmpW, normsW, fW, tailW, hspcL, h0, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13, h14, hm⟩
      let Rbase : Mem 64 → Prop :=
        array64 C.probPtr C.pws ⋆ cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆
          array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆ array64 C.sxPtr sxW ⋆
          array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆
          array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆ array64 C.fStackPtr fW ⋆
          array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW ⋆ C.R
      have hmkSt : ∀ (sm k0 ex sn : List (BitVec 64)) (mF : Mem 64),
          sm.length = 1024 → k0.length = 256 → ex.length = 2304 → sn.length = 384 →
          (array64 C.k012Ptr k0 ⋆ array64 C.scrPtr sm ⋆ array64 C.extPtr ex ⋆
            array64 C.cfgPtr C.cws ⋆ array64 C.snPtr sn ⋆ array64 C.rnPtr rnW ⋆ Rbase) mF →
          BuildSplitState C mF :=
        fun sm k0 ex sn mF hsm hk0 hex hsn hmF =>
          ⟨len', spc1Ws, sm, k0, ex, araW, arivW, sxW, sn, sigW, maskW, rnW, wW, tmpW, normsW, fW,
            tailW, hspcL, hsm, hk0, hex, h3, h4, h5, hsn, h7, h8, h9, h10, h11, h12, h13, h14,
            sep_cast hmF (by dsimp only [Rbase]; fperm)⟩
      sym =>
        fjoin_same (fun (_ : BitVec 64) => True)
        · ftactic =>
          have hmdm := pack_mdm_lo8 (mBV := C.mBV) (degBV := C.degBV) (isMs1 := isMs1) hmLe
          sym =>
            fsteps_nogrp; ftactic =>
              refine call_ms_deriv hDeriv hmdm (ows := k012W) (sws := smallW)
                (R := array64 C.extPtr extW ⋆ array64 C.cfgPtr C.cws ⋆ array64 C.snPtr snW ⋆
                  array64 C.rnPtr rnW ⋆ Rbase)
                (h1'.symm ▸ Nat.le_trans
                  (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmLe) 1))
                  (by decide))
                (h0.symm ▸ Nat.le_refl _) (sep_cast hm (by dsimp only [Rbase]; fperm))
                fun okD k012W' smW' m1 hkL' hsmL' hm1 => ?_
              have hk012' : k012W'.length = 256 := hkL'.trans h1'
              have hsm' : smW'.length = 1024 := hsmL'.trans h0
              cases okD
              · sym => fsteps; tactic =>
                  exact buildSplitState_to_state
                    (hmkSt smW' k012W' extW snW m1 hsm' hk012' h2 h6 (sep_cast hm1 (by fperm)))
              · sym =>
                fstep; ftactic =>
                  refine call_edge_extrap hExtrap C.hnMax C.hgridIn (ows := extW) (sws := smW')
                    (R := array64 C.k012Ptr k012W' ⋆ array64 C.snPtr snW ⋆
                      array64 C.rnPtr rnW ⋆ Rbase)
                    (h2.symm ▸ by decide) (hsm'.symm ▸ by decide)
                    (sep_cast hm1 (by fperm)) fun okE extW' smW'' m2 hextL' hsmL'' hm2 => ?_
                  have hext' : extW'.length = 2304 := hextL'.trans h2
                  have hsm'' : smW''.length = 1024 := hsmL''.trans hsm'
                  cases okE
                  · sym => fsteps; tactic =>
                      exact buildSplitState_to_state
                        (hmkSt smW'' k012W' extW' snW m2 hsm'' hk012' hext' h6
                          (sep_cast hm2 (by fperm)))
                  · have h2m : ((2 : BitVec 64) * C.mBV).toNat = 2 * C.mBV.toNat :=
                      bv64_mul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmLe) (by decide))
                    have hLEq := bv64_two_mul_add1 (x := C.mBV) (Nat.le_trans hmLe (by decide))
                    have hnm1 : (C.nBV - (1 : BitVec 64)).toNat = C.n - 1 := bv64_sub_small hn1
                    let Rsn : Mem 64 → Prop := array64 C.extPtr extW' ⋆ array64 C.scrPtr smW'' ⋆
                        array64 C.cfgPtr C.cws ⋆ array64 C.k012Ptr k012W' ⋆ Rbase
                    sym =>
                      fsteps_nogrp
                      floop_inv (inv := fun (_, kf, ()) mkf => kf.toNat ≤ 32 ∧
                          ∃ snW1 : List (BitVec 64), snW1.length = 384 ∧
                            (array64 C.snPtr snW1 ⋆ array64 C.rnPtr rnW ⋆ Rsn) mkf)
                        (μ := fun (_, kf, ()) => 32 - kf.toNat)
                      · fjump; tactic =>
                          exact ⟨Nat.zero_le _, snW, h6, sep_cast hm2 (by dsimp only [Rsn]; fperm)⟩
                      · ftactic =>
                        rename_i mkf ihkf hkfLe snW1 hsn1L hmkf; sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hkfLt : kf.toNat < 32 := by assumption
                            have hkfInc := bv_inc_n hkfLt (by decide); sym =>
                              fsteps_nogrp
                              fjoin_same (fun (lmax : BitVec 64) =>
                                lmax.toNat < C.n ∧ lmax.toNat ≤ 64)
                              · ftactic =>
                                rename_i lmax hlmaxN hlmax64; sym =>
                                  fsteps_nogrp
                                  floop_inv (inv := fun (_, lag, ()) mlag =>
                                      mlag = mkf ∧ 1 ≤ lag.toNat ∧ lag.toNat ≤ lmax.toNat + 1)
                                    (μ := fun (_, lag, ()) => lmax.toNat + 1 - lag.toNat)
                                  · fjump; tactic => exact ⟨rfl, Nat.le_refl 1, Nat.le_add_left 1 _⟩
                                  · ftactic =>
                                    rename_i ihlag hlag1 hlagLe; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hlagLeM : lag.toNat ≤ lmax.toNat := by assumption
                                        have hlagLt1 := Nat.lt_succ_of_le hlagLeM
                                        have hlagInc := bv_add1_lt_of_le hlagLeM hlmax64; sym =>
                                          fsteps_nogrp; fcall hSinCos; fsteps_nogrp
                                          · tactic => exact dec_sub hlagInc hlagLt1
                                          · tactic =>
                                            exact ⟨rfl, hlagInc ▸ Nat.le_add_left 1 _,
                                              inc_le hlagInc hlagLt1⟩
                                      · fjoin_same (fun (_ : BitVec 64) => True)
                                        · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                                          · fsteps_nogrp
                                            · tactic => exact dec_sub hkfInc hkfLt
                                            · tactic =>
                                              rename_i pkSn _ hpkSn hmSn _ _
                                              exact ⟨inc_le hkfInc hkfLt, pkSn, hpkSn.trans hsn1L,
                                                sep_cast hmSn (by fperm)⟩
                                          · fsteps_nogrp; all_goals tactic => trivial
                                        · fsteps_nogrp; all_goals tactic => trivial
                              · fsteps_nogrp
                                · tactic =>
                                    exact ⟨hnm1 ▸ Nat.sub_lt hn1 (by decide),
                                      hnm1 ▸ Nat.le_trans (Nat.le_of_lt (by assumption))
                                        (Nat.mul_le_mul_left 2 hmLe)⟩
                                · tactic =>
                                    exact ⟨h2m ▸ Nat.lt_of_le_of_lt (by assumption)
                                        (Nat.sub_lt hn1 (by decide)),
                                      h2m ▸ Nat.mul_le_mul_left 2 hmLe⟩
                          · tactic =>
                            exact build_ms_blk_loop_wp hSinCos hSort hComp hCVar C hLEq
                              (hmkSt smW'' k012W' extW' snW1 mkf hsm'' hk012' hext' hsn1L
                                (sep_cast hmkf (by dsimp only [Rsn]; fperm))) hQ hJm
        · fsteps_nogrp
          · ftactic =>
            have hgNe : C.gridIn ≠ 0#64 := by assumption
            have hn2 : (2 : BitVec 64).toNat ≤ C.nBV.toNat := by assumption
            obtain ⟨off, hoffBd, hgp⟩ := C.hgridIn hgNe
            have hCsp := array64_slice_split C.cfgPtr C.cws off C.n hoffBd; rw [← hgp] at hCsp
            have hgLen : 2 ≤ ((C.cws.drop off).take C.n).length := (len_drop_take hoffBd).symm ▸ hn2
            have hmG : (array64 C.gridIn ((C.cws.drop off).take C.n) ⋆
                (array64 C.cfgPtr (C.cws.take off) ⋆
                 array64 (C.cfgPtr + BitVec.ofNat 64 (8 * (off + C.n)))
                   (C.cws.drop (off + C.n)) ⋆ array64 C.extPtr extW ⋆ array64 C.scrPtr smallW ⋆
                 array64 C.k012Ptr k012W ⋆ array64 C.snPtr snW ⋆ array64 C.rnPtr rnW ⋆
                 Rbase)) mem := by rw [hCsp] at hm; exact sep_cast hm (by dsimp only [Rbase]; fperm)
            clear hm; sym => fsteps_nogrp; all_goals tactic => trivial
          · tactic => trivial
          · tactic => trivial
    · fsteps_nogrp; all_goals tactic => trivial

/-! ## 10. Branch 3: `AR8` (`buildAr8Sub`) -/

public theorem build_ar8_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAR : Γ.Has "bwen_sc_ar_levinson_durbin" bwenScArLevinsonDurbinSpec)
    (C : BuildCtx) {Jm : Tup Cont [[i64, i64, i64]]} {mem : Mem 64}
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q)
    (hJm : ∀ (iV : BitVec 64) (m' : Mem 64), BuildSplitState C m' →
      Jm.fst (iV, 1#64, C.arQBV, ()) m') :
    wp Γ Q X (buildAr8Sub C.nBV C.arQBV C.arAPtr C.arIvPtr C.sigEffPtr C.rnPtr
      C.wStackPtr C.fStackPtr C.maskPtr Jm) mem := by
  unfold buildAr8Sub; have hn1 := C.hn1; have hnMax := C.hnMax; have harQLe := C.harQLe
  have harQLtN := arQ_lt_n C; unfold bwenMaxDim at hnMax
  rcases hSt with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  let Rloc : Mem 64 → Prop :=
    array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆ cell64 C.spc1LenPtr len' ⋆
      array64 C.spc1Ptr spc1Ws ⋆ array64 C.scrPtr smallW ⋆ array64 C.k012Ptr k012W ⋆
      array64 C.extPtr extW ⋆ array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆
      array64 C.tmpNPtr tmpW ⋆ array64 C.normsPtr normsW ⋆
      array64 (C.scrPtr + BitVec.ofNat 64 (8 * C.scrUsed)) tailW ⋆ C.R
  have hmAR : (array64 C.arAPtr araW ⋆ array64 C.arIvPtr arivW ⋆ array64 C.rnPtr rnW ⋆
      (array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
       array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆ Rloc)) mem :=
    sep_cast hm (by dsimp only [Rloc]; fperm)
  refine call_ar_ld hAR (h9.symm ▸ harQLtN)
    (h3.symm ▸ Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.add_le_add_right harQLe 1)) (by decide))
    (h4.symm ▸ Nat.le_trans (Nat.add_le_add_right harQLe 1) (by decide))
    hmAR fun ok araW' arivW' m1 haraL' harivL' hm1 => ?_
  have hPack : ∀ (wW' fW' : List (BitVec 64)) (mF : Mem 64),
      wW'.length = 3 * C.n → fW'.length = C.fLen →
      (array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
       array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
       array64 C.wStackPtr wW' ⋆ array64 C.fStackPtr fW' ⋆ Rloc) mF → BuildSplitState C mF :=
    fun wW' fW' mF hw' hf' hmF =>
      ⟨len', spc1Ws, smallW, k012W, extW, araW', arivW', sxW, snW, sigW, maskW, rnW, wW', tmpW,
        normsW, fW', tailW, hspcL, h0, h1, h2, haraL'.trans h3, harivL'.trans h4, h5, h6, h7, h8,
        h9, hw', h11, h12, hf', h14, sep_cast hmF (by dsimp only [Rloc]; fperm)⟩
  have hm1Flat : (array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
      array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
      array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆ Rloc) m1 := sep_cast hm1 (by fperm)
  cases ok
  · sym => fsteps; tactic => exact buildSplitState_to_state (hPack wW fW m1 h10 h13 hm1Flat)
  · have hwEq := bv64_two_mul_add1 (x := C.arQBV) (Nat.le_trans harQLe (by decide))
    let wNat := 2 * C.arQBV.toNat + 1
    have hw17 : wNat ≤ 17 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 harQLe) 1
    have hwLeMax : wNat ≤ C.wMax := by
      unfold wNat BuildCtx.wMax BuildCtx.mc
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.le_min.mpr ⟨Nat.le_trans harQLe (by decide),
          Nat.le_trans harQLe (Nat.le_add_left 8 _)⟩)) 1
    have hfGe : C.n * wNat ≤ C.fLen := by
      unfold BuildCtx.fLen; have h1 := Nat.mul_le_mul_left C.n hwLeMax
      have h2 := Nat.le_mul_of_pos_left (C.n * C.wMax) (by decide : 0 < 3)
      rw [Nat.mul_assoc]; exact Nat.le_trans h1 h2
    have hnDef : C.n = C.nBV.toNat := rfl
    sym =>
      fsteps_nogrp
      floop_inv (inv := fun (i, ()) mi => i.toNat ≤ C.n ∧
          ∃ wW1 fW1 : List (BitVec 64), wW1.length = 3 * C.n ∧ fW1.length = C.fLen ∧
            (array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
             array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
             array64 C.wStackPtr wW1 ⋆ array64 C.fStackPtr fW1 ⋆ Rloc) mi)
        (μ := fun (i, ()) => C.n - i.toNat)
      · fjump; tactic => exact ⟨Nat.zero_le _, wW, fW, h10, h13, hm1Flat⟩
      · ftactic =>
        rename_i mi ihi hiLe wW1 fW1 hw1L hf1L hmi; sym =>
          fsteps_nogrp
          · ftactic =>
            have hiLt : i.toNat < C.n := by assumption
            have hiInc := bv_inc_n hiLt hnMax
            have hiwBd := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hiLt) hnMax) hw17
            obtain ⟨rowWs0, Ff, hrowL0, hFsp, hFjoin⟩ := array64_row_focus (base := C.fStackPtr)
              (xs := fW1) (iBV := i) (wBV := (2 : BitVec 64) * C.arQBV + (1 : BitVec 64))
              (n := C.n) (w := wNat) hiLt hwEq (Nat.lt_of_le_of_lt hiwBd (by decide))
              (hf1L.symm ▸ hfGe)
            let rowPtr := C.fStackPtr + i * ((2 : BitVec 64) * C.arQBV + (1 : BitVec 64)) * 8
            have hmi' : (array64 rowPtr rowWs0 ⋆ array64 C.arAPtr araW' ⋆
                array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆ array64 C.sigEffPtr sigW ⋆
                array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW1 ⋆ (Ff ⋆ Rloc)) mi := by
              rw [hFsp] at hmi; exact sep_cast hmi (by dsimp only [rowPtr]; fperm)
            clear hmi; sym =>
              fsteps_nogrp
              floop_inv (inv := fun (t, ()) mt => t.toNat ≤ wNat ∧
                  ∃ rowWs : List (BitVec 64), rowWs.length = wNat ∧
                    (array64 rowPtr rowWs ⋆ array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆
                     array64 C.rnPtr rnW ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
                     array64 C.wStackPtr wW1 ⋆ (Ff ⋆ Rloc)) mt)
                (μ := fun (t, ()) => wNat - t.toNat)
              · fjump; tactic => exact ⟨Nat.zero_le _, rowWs0, hrowL0, hmi'⟩
              · ftactic =>
                rename_i mt iht htLe rowWs hrowL hmt; sym =>
                  fsteps_nogrp
                  · tactic => exact dec_sub_n (by assumption) (Nat.le_trans hw17 (by decide))
                  · tactic =>
                    refine ⟨inc_le_n (by assumption) (Nat.le_trans hw17 (by decide)), _, ?_,
                      sep_cast (by assumption) (by fperm)⟩
                    exact Eq.trans (by assumption) hrowL
                  · fjoin_same (fun (ord : BitVec 64) =>
                      ord.toNat ≤ i.toNat ∧ ord.toNat ≤ C.arQBV.toNat)
                    · ftactic =>
                      rename_i ord hordI hordQ
                      have hord9 : ord.toNat + 1 ≤ 1048576 := Nat.le_trans
                        (Nat.add_le_add_right (Nat.le_trans hordQ harQLe) 1) (by decide)
                      sym =>
                        fsteps_nogrp
                        floop_inv (inv := fun (j, ()) mj => 1 ≤ j.toNat ∧ j.toNat ≤ ord.toNat + 1 ∧
                            ∃ rowWs2 : List (BitVec 64), rowWs2.length = wNat ∧
                              (array64 rowPtr rowWs2 ⋆ array64 C.arAPtr araW' ⋆
                               array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
                               array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
                               array64 C.wStackPtr wW1 ⋆ (Ff ⋆ Rloc)) mj)
                          (μ := fun (j, ()) => ord.toNat + 1 - j.toNat)
                        · fjump; tactic =>
                            rename_i pkRow _ hpkRow hmRow _ _
                            exact ⟨Nat.le_refl 1, Nat.le_add_left 1 _, pkRow, hpkRow.trans hrowL,
                              sep_cast hmRow (by fperm)⟩
                        · ftactic =>
                          rename_i mj ihj hj1 hjLe rowWs2 hrowL2 hmj; sym =>
                            fsteps_nogrp
                            · tactic => exact dec_sub_n (Nat.lt_succ_of_le (by assumption)) hord9
                            · tactic =>
                                have hjLt := Nat.lt_succ_of_le (by assumption : j.toNat ≤ ord.toNat)
                                have h := bv_inc_n hjLt hord9
                                rename_i pkJ _ hpkJ hmJ
                                exact ⟨h ▸ Nat.le_add_left 1 _, inc_le h hjLt, pkJ,
                                  hpkJ.trans hrowL2, sep_cast hmJ (by fperm)⟩
                            · tactic => exact dec_sub hiInc hiLt
                            · tactic =>
                                rename_i pkW _ hpkW hmW
                                obtain ⟨fW2, hf2L, hFJ⟩ := hFjoin rowWs2 hrowL2
                                refine ⟨inc_le hiInc hiLt, pkW, fW2, hpkW.trans hw1L,
                                  hf2L.trans hf1L, ?_⟩
                                rw [← hFJ]; exact sep_cast hmW (by dsimp only [rowPtr]; fperm)
                    · fsteps_nogrp
                      · tactic => exact ⟨Nat.le_refl _, Nat.le_of_lt (by assumption)⟩
                      · tactic => exact ⟨Nat.le_of_not_lt (by assumption), Nat.le_refl _⟩
          · tactic => exact hJm i mi (hPack wW1 fW1 mi hw1L hf1L hmi)

/-! ## 11. EXPORT 2 (`bwen_spectral_cond_apply_bytes`) Framing Helpers -/

public theorem bytes_split_at (p : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hlt : bs.length < 2 ^ 60) :
    bytes p bs = (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k)) := by
  have h1 := eq_append_At p (bs.take k) (bs.drop k)
    (by rw [List.length_take_of_le hk, List.length_drop, Nat.add_sub_of_le hk]
        exact Nat.le_of_lt (Nat.lt_trans hlt (by decide : 2 ^ 60 < 2 ^ 64)))
  rw [List.take_append_drop, List.length_take_of_le hk] at h1; exact h1

public theorem bv64_spc1_max_toNat {nBV bc : BitVec 64}
    (hn : nBV.toNat ≤ bwenMaxDim) (hbc : bc.toNat ≤ 64) :
    ((64 : BitVec 64) + 2 * (bc + 1) * nBV * 8 + nBV * 8).toNat =
      64 + 2 * (bc.toNat + 1) * nBV.toNat * 8 + nBV.toNat * 8 := by
  unfold bwenMaxDim at hn
  have hbc1 := Nat.add_le_add_right hbc 1; have h2bc := Nat.mul_le_mul_left 2 hbc1
  have hnw := Nat.mul_le_mul h2bc hn; have hnw8 := Nat.mul_le_mul_right 8 hnw
  have h64nw := Nat.add_le_add_left hnw8 64; have hn8 := Nat.mul_le_mul_right 8 hn
  simp only [BitVec.toNat_add, BitVec.toNat_mul, show (1 : BitVec 64).toNat = 1 from rfl,
    show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    show (64 : BitVec 64).toNat = 64 from rfl]
  rw [mod64_of_le hbc1 (by decide), mod64_of_le h2bc (by decide), mod64_of_le hnw (by decide),
    mod64_of_le hnw8 (by decide), mod64_of_le h64nw (by decide), mod64_of_le hn8 (by decide),
    mod64_of_le (Nat.add_le_add h64nw hn8) (by decide)]
public theorem bv64_scr_cap_toNat {nBV pBV mc : BitVec 64}
    (hn : nBV.toNat ≤ bwenMaxDim) (hp : pBV.toNat ≤ bwenMaxDim) (hmc : mc.toNat ≤ 32) :
    ((4096 : BitVec 64) + 3 * nBV * (2 * mc + 1) + 8 * nBV + 2 * pBV + 256).toNat =
      4096 + 3 * nBV.toNat * (2 * mc.toNat + 1) + 8 * nBV.toNat + 2 * pBV.toNat + 256 := by
  unfold bwenMaxDim at hn hp
  have h2m := Nat.mul_le_mul_left 2 hmc; have h2m1 := Nat.add_le_add_right h2m 1
  have h3n := Nat.mul_le_mul_left 3 hn; have hnw := Nat.mul_le_mul h3n h2m1
  have h4nw := Nat.add_le_add_left hnw 4096; have h8n := Nat.mul_le_mul_left 8 hn
  have h4nw8 := Nat.add_le_add h4nw h8n; have h2p := Nat.mul_le_mul_left 2 hp
  have h4nw82 := Nat.add_le_add h4nw8 h2p
  simp only [BitVec.toNat_add, BitVec.toNat_mul, show (1 : BitVec 64).toNat = 1 from rfl,
    show (2 : BitVec 64).toNat = 2 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl, show (256 : BitVec 64).toNat = 256 from rfl,
    show (4096 : BitVec 64).toNat = 4096 from rfl]
  rw [mod64_of_le h2m (by decide), mod64_of_le h2m1 (by decide), mod64_of_le h3n (by decide),
    mod64_of_le hnw (by decide), mod64_of_le h4nw (by decide), mod64_of_le h8n (by decide),
    mod64_of_le h4nw8 (by decide), mod64_of_le h2p (by decide), mod64_of_le h4nw82 (by decide),
    mod64_of_le (Nat.add_le_add_right h4nw82 256) (by decide)]
public theorem cond_work_focus5 {workPtr outBV spcMaxBV : BitVec 64} {wb : List UInt8}
    {outN spcN scrN : Nat}
    (hout : outBV.toNat = outN) (hspc : spcMaxBV.toNat = spcN) (hspc8 : spcN % 8 = 0)
    (hfit : outN + 8 + spcN + scrN * 8 ≤ wb.length) (hwb60 : wb.length < 2 ^ 60) :
    ∃ (outBs : List UInt8) (len0 : BitVec 64) (spc1Ws scrWs : List (BitVec 64))
      (F : Mem 64 → Prop), outBs.length = outN ∧ spc1Ws.length * 8 = spcN ∧ scrWs.length = scrN ∧
      bytes workPtr wb = (bytes workPtr outBs ⋆ cell64 (workPtr + outBV) len0 ⋆
        array64 (workPtr + outBV + (8 : BitVec 64)) spc1Ws ⋆
        array64 (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrWs ⋆ F) ∧
      ∀ (outBs' : List UInt8) (len' : BitVec 64) (spc1Bs' : List UInt8) (scrWs' : List (BitVec 64)),
        outBs'.length = outN → spc1Bs'.length = spcN → scrWs'.length = scrN →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take outN = outBs' ∧
          (wb'.drop outN).take 8 = bytes64 [len'] ∧ (wb'.drop (outN + 8)).take spcN = spc1Bs' ∧
          (bytes workPtr outBs' ⋆ cell64 (workPtr + outBV) len' ⋆
            bytes (workPtr + outBV + (8 : BitVec 64)) spc1Bs' ⋆
            array64 (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrWs' ⋆ F) =
          bytes workPtr wb' := by
  have hfit3 := le_of_add_le_left hfit; have hfit2 := le_of_add_le_left hfit3
  have hfit1 := le_of_add_le_left hfit2; have h8eq : (8#64 : BitVec 64) = (8 : BitVec 64) := rfl
  have houtEq : BitVec.ofNat 64 outN = outBV := BitVec.eq_of_toNat_eq
    (by rw [BitVec.toNat_ofNat, hout, Nat.mod_eq_of_lt (hout.symm ▸ outBV.isLt)])
  have hspcEq : BitVec.ofNat 64 spcN = spcMaxBV := BitVec.eq_of_toNat_eq
    (by rw [BitVec.toNat_ofNat, hspc, Nat.mod_eq_of_lt (hspc.symm ▸ spcMaxBV.isLt)])
  let outBs := wb.take outN; let lenBs := (wb.drop outN).take 8
  let spcBs := (wb.drop (outN + 8)).take spcN; let restBs := wb.drop (outN + 8 + spcN + scrN * 8)
  let scrBs := (wb.drop (outN + 8 + spcN)).take (scrN * 8)
  have hlenL : lenBs.length = 8 := len_drop_take hfit2
  have hspcL : spcBs.length = spcN := len_drop_take hfit3
  have hscrL : scrBs.length = scrN * 8 := len_drop_take hfit
  obtain ⟨lenWs, _, hlenW, hlenA⟩ := bytes_mod8_to_array64 (p := workPtr + outBV) (bs := lenBs)
    (hlenL.symm ▸ rfl) (hlenL.symm ▸ by decide)
  rcases lenWs with _ | ⟨len0, _ | ⟨_, tl⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlenW
  · exact absurd (hlenL ▸ hlenW) (by decide)
  · obtain ⟨spc1Ws, _, hspcW, hspcA⟩ := bytes_mod8_to_array64
      (p := workPtr + outBV + (8 : BitVec 64)) (bs := spcBs) (hspcL.symm ▸ hspc8)
      (hspcL.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit3) hwb60)
    obtain ⟨scrWs, _, hscrW, hscrA⟩ := bytes_mod8_to_array64
      (p := workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (bs := scrBs)
      (hscrL.symm ▸ Nat.mul_mod_left scrN 8)
      (hscrL.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit) hwb60)
    rw [show array64 (workPtr + outBV) [len0] = cell64 (workPtr + outBV) len0 by
      simp only [array64_cons, array64_nil, sep_emp]] at hlenA
    let pRest := workPtr + outBV + (8 : BitVec 64) + spcMaxBV + BitVec.ofNat 64 (scrN * 8)
    refine ⟨outBs, len0, spc1Ws, scrWs, bytes pRest restBs, List.length_take_of_le hfit1,
      hspcW.trans hspcL, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) (hscrW.trans hscrL),
      ?_, ?_⟩
    · have hdl : ∀ k, (wb.drop k).length < 2 ^ 60 := fun k =>
        Nat.lt_of_le_of_lt (List.length_drop ▸ Nat.sub_le _ _) hwb60
      rw [bytes_split_at workPtr wb outN hfit1 hwb60, houtEq,
        bytes_split_at (workPtr + outBV) (wb.drop outN) 8
          (List.length_drop ▸ Nat.le_sub_of_add_le' hfit2) (hdl _), List.drop_drop, h8eq,
        bytes_split_at (workPtr + outBV + (8 : BitVec 64)) (wb.drop (outN + 8)) spcN
          (List.length_drop ▸ Nat.le_sub_of_add_le' hfit3) (hdl _), List.drop_drop, hspcEq,
        bytes_split_at (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (wb.drop (outN + 8 + spcN))
          (scrN * 8) (List.length_drop ▸ Nat.le_sub_of_add_le' hfit) (hdl _), List.drop_drop]
      change (bytes workPtr outBs ⋆ (bytes (workPtr + outBV) lenBs ⋆
        (bytes (workPtr + outBV + (8 : BitVec 64)) spcBs ⋆
          (bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrBs ⋆ bytes pRest restBs)))) = _
      rw [← hlenA, ← hspcA, ← hscrA]; fperm
    · intro outBs' len' spc1Bs' scrWs' ho' hs' hsc'
      let wb' := outBs' ++ bytes64 [len'] ++ spc1Bs' ++ bytes64 scrWs' ++ restBs
      have hlen1 : (bytes64 [len']).length = 8 := by rw [bytes64_length]; rfl
      have hlenS : (bytes64 scrWs').length = scrN * 8 := by rw [bytes64_length, hsc', Nat.mul_comm]
      have hrestL : restBs.length = wb.length - (outN + 8 + spcN + scrN * 8) := List.length_drop
      refine ⟨wb', by simp only [wb', List.length_append, ho', hlen1, hs', hlenS, hrestL]
                      exact Nat.add_sub_of_le hfit,
        by simp only [wb', List.append_assoc]; exact List.take_left' ho',
        by simp only [wb', List.append_assoc]; rw [List.drop_left' ho', List.take_left' hlen1],
        by simp only [wb', List.append_assoc]
           rw [← List.drop_drop, List.drop_left' ho', List.drop_left' hlen1, List.take_left' hs'],
        ?_⟩
      have hcell' : cell64 (workPtr + outBV) len' = bytes (workPtr + outBV) (bytes64 [len']) := by
        rw [← array64_eq_bytes (workPtr + outBV) [len'] (by simp)]
        simp only [array64_cons, array64_nil, sep_emp]
      have hscr8 : 8 * scrWs'.length ≤ 2 ^ 64 := Nat.le_of_lt (by
        rw [hsc', Nat.mul_comm]
        exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit) hwb60)
          (by decide))
      rw [hcell', array64_eq_bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrWs' hscr8]
      have hJ : ∀ p (a b : List UInt8), a.length + b.length < 2 ^ 60 →
          (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b) = bytes p (a ++ b) :=
        fun p a b h => (eq_append_At p a b
          (Nat.le_of_lt (Nat.lt_trans h (by decide : 2 ^ 60 < 2 ^ 64)))).symm
      have hassoc : (bytes workPtr outBs' ⋆ bytes (workPtr + outBV) (bytes64 [len']) ⋆
          bytes (workPtr + outBV + (8 : BitVec 64)) spc1Bs' ⋆
          bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (bytes64 scrWs') ⋆
          bytes pRest restBs) = (bytes workPtr outBs' ⋆ (bytes (workPtr + outBV) (bytes64 [len']) ⋆
          (bytes (workPtr + outBV + (8 : BitVec 64)) spc1Bs' ⋆
            (bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (bytes64 scrWs') ⋆
              bytes pRest restBs)))) := by fperm
      have hlt4 : outBs'.length + ((bytes64 [len']).length + (spc1Bs'.length +
          ((bytes64 scrWs').length + restBs.length))) < 2 ^ 60 := by
        rw [ho', hlen1, hs', hlenS, hrestL, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc,
          Nat.add_sub_of_le hfit]; exact hwb60
      have hlt3 := Nat.lt_of_le_of_lt (Nat.le_add_left _ outBs'.length) hlt4
      have hlt2 := Nat.lt_of_le_of_lt (Nat.le_add_left _ (bytes64 [len']).length) hlt3
      have hlt1 := Nat.lt_of_le_of_lt (Nat.le_add_left _ spc1Bs'.length) hlt2
      rw [hassoc, show pRest = workPtr + outBV + (8 : BitVec 64) + spcMaxBV +
          BitVec.ofNat 64 (bytes64 scrWs').length by rw [hlenS], hJ _ _ _ hlt1,
        show workPtr + outBV + (8 : BitVec 64) + spcMaxBV =
          workPtr + outBV + (8 : BitVec 64) + BitVec.ofNat 64 spc1Bs'.length by rw [hs', hspcEq],
        hJ _ _ _ (by rw [List.length_append]; exact hlt2),
        show workPtr + outBV + (8 : BitVec 64) =
          workPtr + outBV + BitVec.ofNat 64 (bytes64 [len']).length by rw [hlen1, h8eq],
        hJ _ _ _ (by simp only [List.length_append]; exact hlt3),
        show workPtr + outBV = workPtr + BitVec.ofNat 64 outBs'.length by rw [ho', houtEq],
        hJ _ _ _ (by simp only [List.length_append]; exact hlt4)]
      simp only [wb', List.append_assoc]
  · rw [hlenL] at hlenW
    exact absurd (Nat.le_of_eq hlenW) (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 8 < 16)
      (Nat.mul_le_mul_right 8 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le tl.length))))))

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntryBranches
