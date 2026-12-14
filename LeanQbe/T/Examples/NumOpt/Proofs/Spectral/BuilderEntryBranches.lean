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
public theorem bv64_two_mul_add1 {x : BitVec 64} (hx : x.toNat ≤ 64) :
    ((2 : BitVec 64) * x + (1 : BitVec 64)).toNat = 2 * x.toNat + 1 := by
  have h2 : (2 : BitVec 64).toNat = 2 := rfl; have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hm := bv64_mul_small (a := (2 : BitVec 64)) (b := x) (by rw [h2]; omega)
  rw [bv64_add_small (by rw [hm, h2, h1]; omega), hm, h2, h1]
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
  rw [array64_split_at base xs off (by omega),
    array64_split_add base (xs.drop off) off len (by simp only [List.length_drop]; omega),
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
    have hst1 : 1 ≤ st := by rw [hst]; exact Nat.div_pos (by omega) hns
    have hmul : (c + 1) * st ≤ ns * st := Nat.mul_le_mul_right st hc
    have hdiv : ns * st ≤ p := by rw [hst]; exact Nat.mul_div_le p ns
    rw [Nat.succ_mul] at hmul; omega
  · rw [ite_eq_right hlt] at hst; rw [hst, Nat.mul_one]; omega

public theorem array64_row_focus {base : BitVec 64} {xs : List (BitVec 64)}
    {iBV wBV : BitVec 64} {n w : Nat}
    (hi : iBV.toNat < n) (hw : wBV.toNat = w) (hmu : iBV.toNat * w < 2 ^ 64)
    (hL : n * w ≤ xs.length) :
    ∃ (rowWs : List (BitVec 64)) (F : Mem 64 → Prop),
      rowWs.length = w ∧
      array64 base xs = (array64 (base + iBV * wBV * 8) rowWs ⋆ F) ∧
      (∀ rowWs' : List (BitVec 64), rowWs'.length = w →
        ∃ xs' : List (BitVec 64), xs'.length = xs.length ∧
          (array64 (base + iBV * wBV * 8) rowWs' ⋆ F) = array64 base xs') := by
  have hmul : (iBV * wBV).toNat = iBV.toNat * w := by
    rw [bv64_mul_small (by rw [hw]; exact hmu), hw]
  have hbd : iBV.toNat * w + w ≤ xs.length := by
    have h1 := Nat.mul_le_mul_right w hi; rw [Nat.succ_mul] at h1; omega
  have hptr : base + BitVec.ofNat 64 (8 * (iBV.toNat * w)) = base + iBV * wBV * 8 := by
    rw [bv64_mul8_eq _ hmul]
  let off := iBV.toNat * w
  refine ⟨(xs.drop off).take w,
    array64 base (xs.take off) ⋆
      array64 (base + BitVec.ofNat 64 (8 * (off + w))) (xs.drop (off + w)),
    by simp only [List.length_take, List.length_drop]; omega, ?_, ?_⟩
  · rw [array64_slice_split base xs off w hbd, hptr]; fperm
  · intro rowWs' hrL
    refine ⟨xs.take off ++ rowWs' ++ xs.drop (off + w),
      by simp only [List.length_append, List.length_take, List.length_drop, hrL]; omega, ?_⟩
    have hJ := array64_slice_join base (off := off) (len := w) (xs.take off) rowWs'
      (xs.drop (off + w)) (by simp only [List.length_take]; omega) hrL
    rw [hptr] at hJ; rw [← hJ]; fperm

public theorem array64_col_focus {base : BitVec 64} {xs : List (BitVec 64)}
    {cBV stBV nBV : BitVec 64} {p n : Nat}
    (hc : cBV.toNat * stBV.toNat < p) (hn : nBV.toNat = n)
    (hpM : p ≤ bwenMaxDim) (hnM : n ≤ bwenMaxDim) (hL : n * p ≤ xs.length) :
    ∃ (colWs : List (BitVec 64)) (F : Mem 64 → Prop),
      colWs.length = n ∧ array64 base xs = (array64 (base + cBV * stBV * nBV * 8) colWs ⋆ F) := by
  unfold bwenMaxDim at hpM hnM
  have h1 : (cBV * stBV).toNat = cBV.toNat * stBV.toNat := bv64_mul_small (by omega)
  have hnp : p * n ≤ 1048576 * 1048576 := Nat.mul_le_mul hpM hnM
  have h2 : cBV.toNat * stBV.toNat * n ≤ p * n := Nat.mul_le_mul_right n (Nat.le_of_lt hc)
  have hL' : p * n ≤ xs.length := by rw [Nat.mul_comm]; exact hL
  obtain ⟨colWs, F, hlen, hsp, _⟩ :=
    array64_row_focus (base := base) (xs := xs) (iBV := cBV * stBV) (wBV := nBV) (n := p) (w := n)
      (by omega) hn (by rw [h1]; omega) hL'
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
  unfold BuildCtx.scrUsed BuildCtx.fLen BuildCtx.wMax BuildCtx.mc BuildCtx.n BuildCtx.p; omega
@[expose] public def BuildState (C : BuildCtx) (m : Mem 64) : Prop :=
  ∃ (len' : BitVec 64) (spc1Ws scrWs : List (BitVec 64)), spc1Ws.length = C.spc1Len ∧
    scrWs.length = C.scrLen ∧ (array64 C.probPtr C.pws ⋆ array64 C.cfgPtr C.cws ⋆
      cell64 C.spc1LenPtr len' ⋆ array64 C.spc1Ptr spc1Ws ⋆ array64 C.scrPtr scrWs ⋆ C.R) m
@[expose] public def BuildPost (C : BuildCtx) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (m' : Mem 64), BuildState C m' → Q (ok, ()) m'
@[expose] public def BuildSplitState (C : BuildCtx) (m : Mem 64) : Prop :=
  ∃ (len' : BitVec 64)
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
  have hdl : ∀ k, (scrWs.drop k).length = C.scrLen - k := fun _ => by rw [List.length_drop, hscrL]
  have hp : ∀ off len : Nat, off + len ≤ C.scrLen →
      array64 (C.scrPtr + BitVec.ofNat 64 (8 * off)) (scrWs.drop off) =
        (array64 (C.scrPtr + BitVec.ofNat 64 (8 * off)) ((scrWs.drop off).take len) ⋆
          array64 (C.scrPtr + BitVec.ofNat 64 (8 * (off + len))) (scrWs.drop (off + len))) :=
    fun off len h => by rw [array64_peel (len := len) (by rw [hdl]; omega), List.drop_drop]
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
      array64_split_at C.scrPtr scrWs 1024 (by omega), hp 1024 256 (by omega),
      hp 1280 2304 (by omega), hp 3584 80 (by omega), hp 3664 16 (by omega), hp 3680 32 (by omega),
      hp 3712 384 (by omega), hp 4096 C.n (by omega), hp (4096 + C.n) C.n (by omega),
      show 4096 + C.n + C.n = 4096 + 2 * C.n by omega, hp (4096 + 2 * C.n) C.n (by omega),
      show 4096 + 2 * C.n + C.n = 4096 + 3 * C.n by omega,
      hp (4096 + 3 * C.n) (3 * C.n) (by omega),
      show 4096 + 3 * C.n + 3 * C.n = 4096 + 6 * C.n by omega,
      hp (4096 + 6 * C.n) (2 * C.n) (by omega),
      show 4096 + 6 * C.n + 2 * C.n = 4096 + 8 * C.n by omega,
      hp (4096 + 8 * C.n) (2 * C.p) (by omega), hp (4096 + 8 * C.n + 2 * C.p) C.fLen (by omega)]
    unfold BuildCtx.scrUsed BuildCtx.n BuildCtx.p; fperm
  refine ⟨len', spc1Ws, scrWs.take 1024, (scrWs.drop 1024).take 256, (scrWs.drop 1280).take 2304,
    (scrWs.drop 3584).take 80, (scrWs.drop 3664).take 16, (scrWs.drop 3680).take 32,
    (scrWs.drop 3712).take 384, (scrWs.drop 4096).take C.n, (scrWs.drop (4096 + C.n)).take C.n,
    (scrWs.drop (4096 + 2 * C.n)).take C.n, (scrWs.drop (4096 + 3 * C.n)).take (3 * C.n),
    (scrWs.drop (4096 + 6 * C.n)).take (2 * C.n), (scrWs.drop (4096 + 8 * C.n)).take (2 * C.p),
    (scrWs.drop (4096 + 8 * C.n + 2 * C.p)).take C.fLen, scrWs.drop C.scrUsed,
    hspcL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [List.length_take, List.length_drop, hscrL, BuildCtx.scrUsed]; try omega)
  rw [hall] at hm; exact sep_cast hm (by fperm)

public theorem buildSplitState_to_state {C : BuildCtx} {m : Mem 64} (h : BuildSplitState C m) :
    BuildState C m := by
  rcases h with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  have hU := C.scrUsed_le
  let full := smallW ++ k012W ++ extW ++ araW ++ arivW ++ sxW ++ snW ++ sigW ++ maskW ++
    rnW ++ wW ++ tmpW ++ normsW ++ fW ++ tailW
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
      show 3680 + 32 = 3712 from rfl, show 3712 + 384 = 4096 from rfl,
      show 4096 + C.nBV.toNat + C.nBV.toNat = 4096 + 2 * C.nBV.toNat by omega,
      show 4096 + 2 * C.nBV.toNat + C.nBV.toNat = 4096 + 3 * C.nBV.toNat by omega,
      show 4096 + 3 * C.nBV.toNat + 3 * C.nBV.toNat = 4096 + 6 * C.nBV.toNat by omega,
      show 4096 + 6 * C.nBV.toNat + 2 * C.nBV.toNat = 4096 + 8 * C.nBV.toNat by omega]
  refine ⟨len', spc1Ws, full, hspcL, by
    simp only [full, List.length_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, BuildCtx.scrUsed] at hU ⊢; omega, ?_⟩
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
  [to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0,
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
  [after_call "bwen_sc_ar_levinson_durbin", to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   after_call "bwen_sc_ms_smooth_kernel", to_jnz 1, jnzT,
   after_call "bwen_sc_build_edge_extrap", to_jnz 1, jnzT,
   after_call "bwen_sc_compose_filter", to_jnz 1, jnzT]
c0_subexpr! buildMs012Sub from buildNonIdSub at
  [to_group 1, entry, to_group 1, entry, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzF]
c0_subexpr! buildMsBlkLoopSub from buildMs012Sub at
  [to_group 1, body 0, to_group 1, body 0,
   after_call "bwen_sc_ms_deriv_kernels", to_jnz 1, jnzT,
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
  refine ⟨hnMax, ws.take nBV.toNat, _, hsp, by simp only [List.length_take]; omega,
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
  exact nat_testBit_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hle))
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
  have h1 := Nat.mul_le_mul (by omega : 2 * mv ≤ 64) (by omega : min n (max (mv + 1) 2) ≤ 33); omega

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
  have hextBd := ext_buf_bd (n := nBV.toNat) (by dsimp only at hmv; omega) hoL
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
      (fun _ => by simp only [gWs, List.length_take, List.length_drop]; omega), hextBd, hsL,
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
  have hextBd := ext_buf_bd (n := nBV.toNat) (by dsimp only at hmv; omega) heL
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
  sym =>
    floop_inv (inv := fun (i, ()) mi => i.toNat ≤ nBV.toNat ∧
        ∃ wW1 fM1 : List (BitVec 64), wW1.length = wW.length ∧ fM1.length = fMainW.length ∧
          (array64 fStackPtr fM1 ⋆ array64 f0TmpPtr f0W ⋆ array64 arAPtr araW ⋆
            array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
            array64 wStackPtr wW1 ⋆ R) mi) (μ := fun (i, ()) => nBV.toNat - i.toNat)
    · fjump; tactic => exact ⟨by omega, wW, fMainW, rfl, rfl, hm⟩
    · ftactic =>
      rename_i mi ihi hiLe wW1 fM1 hw1L hf1L hmi
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hiLt : i.toNat < nBV.toNat := by assumption
          have hiInc := bv64_add1_toNat i (by omega)
          have hwhBd := Nat.mul_le_mul (by omega : i.toNat ≤ 1048576) (by omega : whBV.toNat ≤ 65)
          have hw0Bd := Nat.mul_le_mul (by omega : i.toNat ≤ 1048576) (by omega : w0BV.toNat ≤ 33)
          obtain ⟨hrowWs0, Fh, hhrowL0, hFsp, hFjoin⟩ := array64_row_focus (base := fStackPtr)
            (xs := fM1) (iBV := i) (wBV := whBV) (n := nBV.toNat) (w := whBV.toNat)
            hiLt rfl (by omega) (by omega)
          obtain ⟨f0rowWs, F0, hf0rowL, hF0sp, _⟩ := array64_row_focus (base := f0TmpPtr)
            (xs := f0W) (iBV := i) (wBV := w0BV) (n := nBV.toNat) (w := w0BV.toNat)
            hiLt rfl (by omega) (by omega)
          let hrowPtr := fStackPtr + i * whBV * 8; let f0rowPtr := f0TmpPtr + i * w0BV * 8
          let Rrow : Mem 64 → Prop := Fh ⋆ F0 ⋆ R
          have hmi' : (array64 hrowPtr hrowWs0 ⋆ array64 f0rowPtr f0rowWs ⋆ array64 arAPtr araW ⋆
              array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
              array64 wStackPtr wW1 ⋆ Rrow) mi := by
            rw [hFsp, hF0sp] at hmi
            exact sep_cast hmi (by dsimp only [Rrow, hrowPtr, f0rowPtr]; fperm)
          clear hmi
          sym =>
            fsteps_nogrp
            floop_inv (inv := fun (t, ()) mt => t.toNat ≤ whBV.toNat ∧
                ∃ hrowWs : List (BitVec 64), hrowWs.length = whBV.toNat ∧
                  (array64 hrowPtr hrowWs ⋆ array64 f0rowPtr f0rowWs ⋆ array64 arAPtr araW ⋆
                    array64 arIvPtr arivW ⋆ array64 sigEffPtr sigW ⋆ array64 maskPtr maskW ⋆
                    array64 wStackPtr wW1 ⋆ Rrow) mt) (μ := fun (t, ()) => whBV.toNat - t.toNat)
            · fjump; tactic => exact ⟨by omega, hrowWs0, hhrowL0, hmi'⟩
            · ftactic =>
              rename_i mt iht htLe hrowWs hhrowL hmt
              sym =>
                fsteps_nogrp
                · tactic => have htInc := bv64_add1_toNat t (by omega); rw [htInc]; omega
                · tactic =>
                  have htInc := bv64_add1_toNat t (by omega); rename_i pkT _ hpkT hmT
                  exact ⟨by rw [htInc]; omega, pkT, by omega, sep_cast hmT (by fperm)⟩
                · fjoin_same (fun (kk0 : BitVec 64) =>
                    kk0.toNat = if muBV.toNat < i.toNat then i.toNat - muBV.toNat else 0)
                  · ftactic =>
                    rename_i kk0 hkk0
                    sym =>
                      fsteps_nogrp
                      fjoin_same (fun (k1 : BitVec 64) =>
                        k1.toNat = min nBV.toNat (i.toNat + muBV.toNat + 1))
                      · ftactic =>
                        rename_i k1 hk1
                        have hkk0Lo : i.toNat ≤ kk0.toNat + muBV.toNat := by split at hkk0 <;> omega
                        have hkk0Le1 : kk0.toNat ≤ k1.toNat := by split at hkk0 <;> omega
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
                            rename_i mkk ihkk hkkGe hkkLe hrowWs1 hhrowL1 hmkk
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hkkLt : kk.toNat < k1.toNat := by assumption
                                have hkkLtN : kk.toNat < sigW.length := by rw [hsigL]; omega
                                have hkkInc := bv64_add1_toNat kk (by omega)
                                have hkkMu : (kk + muBV - i).toNat =
                                    kk.toNat + muBV.toNat - i.toNat := by
                                  have ha := bv64_add_small (a := kk) (b := muBV) (by omega)
                                  rw [bv64_sub_small (by rw [ha]; omega), ha]
                                have hkkMuLt : (kk + muBV - i).toNat < f0rowWs.length := by
                                  rw [hkkMu, hf0rowL, hw0Eq]; omega
                                have hkkFm : (kk + filtMBV - i).toNat =
                                    kk.toNat + filtMBV.toNat - i.toNat := by
                                  have ha := bv64_add_small (a := kk) (b := filtMBV) (by omega)
                                  rw [bv64_sub_small (by rw [ha]; omega), ha]
                                have hkkFmLt : (kk + filtMBV - i).toNat < hrowWs1.length := by
                                  rw [hkkFm, hhrowL1, hwhEq]; omega
                                sym =>
                                  fsteps_nogrp
                                  fjoin_same (fun (ord : BitVec 64) =>
                                    ord.toNat ≤ kk.toNat ∧ ord.toNat ≤ arQBV.toNat)
                                  · ftactic =>
                                    rename_i ord hordK hordQ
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
                                          exact ⟨by omega, by omega, pkK, by omega,
                                            sep_cast hmK (by fperm)⟩
                                      · ftactic =>
                                        rename_i mjj ihjj hjj1 hjjLe hrowWs2 hhrowL2 hmjj
                                        sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                            have h := bv64_add1_toNat jj (by omega); rw [h]; omega
                                          · tactic =>
                                            have h := bv64_add1_toNat jj (by omega)
                                            rename_i pkJ _ hpkJ hmJ
                                            exact ⟨by rw [h]; omega, by rw [h]; omega, pkJ,
                                              by omega, sep_cast hmJ (by fperm)⟩
                                          · tactic => rw [hkkInc]; omega
                                          · tactic =>
                                            exact ⟨by rw [hkkInc]; omega, by rw [hkkInc]; omega,
                                              hrowWs2, hhrowL2, hmjj⟩
                                  · fsteps_nogrp; all_goals tactic => omega
                              · tactic => rw [hiInc]; omega
                              · tactic =>
                                rename_i pkW _ hpkW hmW
                                obtain ⟨fM2, hfM2L, hFJ⟩ := hFjoin hrowWs1 hhrowL1
                                refine ⟨by rw [hiInc]; omega, pkW, fM2, by omega, by omega, ?_⟩
                                rw [← hFJ, hF0sp]
                                exact sep_cast hmW (by dsimp only [Rrow, hrowPtr, f0rowPtr]; fperm)
                      · fsteps_nogrp; all_goals tactic =>
                          have h1a := bv64_add_small (a := i) (b := muBV) (by omega)
                          have h2a := bv64_add1_toNat (i + muBV) (by rw [h1a]; omega); omega
                  · fsteps_nogrp
                    · tactic => rw [bv64_sub_small (by omega), ite_eq_left (by omega)]
                    · tactic => rw [ite_eq_right (by omega)]; exact h0
        · tactic => exact hJm i wW1 fM1 mi hw1L hf1L hmi

public theorem build_ar8_ms_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSmooth : Γ.Has "bwen_sc_ms_smooth_kernel" bwenScMsSmoothKernelSpec)
    (hExtrap : Γ.Has "bwen_sc_build_edge_extrap" bwenScBuildEdgeExtrapSpec)
    (hComp : Γ.Has "bwen_sc_compose_filter" bwenScComposeFilterSpec)
    (hAR : Γ.Has "bwen_sc_ar_levinson_durbin" bwenScArLevinsonDurbinSpec)
    (C : BuildCtx) {alpha : BitVec 64} {Jm : Tup Cont [[i64, i64, i64]]} {mem : Mem 64}
    (hSt : BuildSplitState C mem) (hQ : BuildPost C Q)
    (hJm : ∀ (iV filtMBV : BitVec 64) (m' : Mem 64),
      filtMBV.toNat ≤ 32 → filtMBV.toNat ≤ C.mc →
      (∀ mCap : Nat, C.mBV.toNat ≤ mCap → 2 * filtMBV.toNat ≤ 2 * mCap + 16) →
      BuildSplitState C m' → Jm.fst (iV, 1#64, filtMBV, ()) m') :
    wp Γ Q X (buildAr8MsSub C.scrPtr C.nBV alpha C.mBV C.degBV C.arQBV C.gridIn
      C.k012Ptr C.extPtr C.arAPtr C.arIvPtr C.sigEffPtr C.rnPtr C.wStackPtr
      C.fStackPtr C.maskPtr Jm) mem := by
  unfold buildAr8MsSub
  have hnDef : C.n = C.nBV.toNat := rfl
  have hn1 := C.hn1; have hnMax := C.hnMax; have harQLe := C.harQLe
  have harQLtN : C.arQBV.toNat < C.nBV.toNat := by
    by_cases h : 1 < C.nBV.toNat
    · exact C.harQLtN h
    · have := C.harQZeroIfN1 (by omega); omega
  have hmLe := C.hmLe
  unfold bwenMaxDim at hnMax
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
  refine call_ar_ld hAR (by rw [h9]; omega) (by rw [h3]; omega) (by rw [h4]; omega) hmAR
    fun ok araW' arivW' m1 haraL' harivL' hm1 => ?_
  cases ok
  · sym => fsteps; tactic =>
      exact buildSplitState_to_state
        (hmkSt smallW k012W extW araW' arivW' m1 h0 h1 h2 (by omega) (by omega)
          (sep_cast hm1 (by fperm)))
  · sym =>
      fstep
      fjoin_same (fun (mu0 : BitVec 64) => mu0.toNat = min C.mBV.toNat 16)
      · ftactic =>
        rename_i mu0 hmu0
        sym =>
          fjoin_same (fun (mu : BitVec 64) =>
            mu.toNat ≤ 16 ∧ mu.toNat ≤ C.mBV.toNat ∧ mu.toNat + C.arQBV.toNat ≤ 32)
          · ftactic =>
            rename_i mu hmu16 hmuM hmuQ
            refine call_ms_smooth hSmooth (ows := k012W) (sws := smallW)
              (R := array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
                array64 C.extPtr extW ⋆ array64 C.cfgPtr C.cws ⋆ array64 C.sigEffPtr sigW ⋆
                array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆ Rbase)
              (by dsimp only; rw [h1]; omega) (by rw [h0]; omega)
              (sep_cast hm1 (by fperm)) fun okS k012W' smallW' m2 hk012L' hsmallL' hm2 => ?_
            cases okS
            · sym => fsteps; tactic =>
                exact buildSplitState_to_state
                  (hmkSt smallW' k012W' extW araW' arivW' m2 (by omega) (by omega) h2
                    (by omega) (by omega) (sep_cast hm2 (by fperm)))
            · sym =>
              fstep; ftactic =>
                refine call_edge_extrap hExtrap C.hnMax C.hgridIn (ows := extW) (sws := smallW')
                  (R := array64 C.k012Ptr k012W' ⋆ array64 C.arAPtr araW' ⋆
                    array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆ array64 C.sigEffPtr sigW ⋆
                    array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆
                    Rbase)
                  (by rw [h2]; omega) (by omega)
                  (sep_cast hm2 (by fperm)) fun okE extW' smallW'' m3 hextL' hsmallL'' hm3 => ?_
                cases okE
                · sym => fsteps; tactic =>
                    exact buildSplitState_to_state
                      (hmkSt smallW'' k012W' extW' araW' arivW' m3 (by omega) (by omega)
                        (by omega) (by omega) (by omega) (sep_cast hm3 (by fperm)))
                · have hfmEq : (mu + C.arQBV).toNat = mu.toNat + C.arQBV.toNat :=
                    bv64_add_small (by omega)
                  have hw0Eq := bv64_two_mul_add1 (x := mu) (by omega)
                  have hwhEq := bv64_two_mul_add1 (x := mu + C.arQBV) (by omega)
                  let filtMBV := mu + C.arQBV
                  let w0BV := (2 : BitVec 64) * mu + (1 : BitVec 64)
                  let whBV := (2 : BitVec 64) * filtMBV + (1 : BitVec 64)
                  have hfmMc : filtMBV.toNat ≤ C.mc := by
                    unfold BuildCtx.mc; dsimp only [filtMBV]; omega
                  have hwhLe : whBV.toNat ≤ C.wMax := by
                    unfold BuildCtx.wMax BuildCtx.mc; dsimp only [whBV, filtMBV] at hwhEq ⊢; omega
                  have hw0Le : w0BV.toNat ≤ whBV.toNat := by
                    dsimp only [w0BV, whBV, filtMBV]; rw [hw0Eq, hwhEq, hfmEq]; omega
                  have hF2Bd : C.n * whBV.toNat + C.n * w0BV.toNat ≤ fW.length := by
                    rw [h13]; unfold BuildCtx.fLen
                    have h1a := Nat.mul_le_mul_left C.n hwhLe
                    have h1b := Nat.mul_le_mul_left C.n (Nat.le_trans hw0Le hwhLe)
                    have h3a : 3 * C.n * C.wMax = C.n * C.wMax + C.n * C.wMax + C.n * C.wMax := by
                      rw [Nat.mul_assoc]; omega
                    omega
                  have hnwhEq : (C.nBV * whBV).toNat = C.n * whBV.toNat := by
                    have hbd := Nat.mul_le_mul hnMax (by rw [hwhEq, hfmEq]; omega : whBV.toNat ≤ 65)
                    exact bv64_mul_small (by omega)
                  let f0TmpPtr := C.fStackPtr + C.nBV * whBV * 8
                  have hf0Ptr : C.fStackPtr + BitVec.ofNat 64 (8 * (C.n * whBV.toNat)) =
                      f0TmpPtr := by dsimp only [f0TmpPtr]; rw [bv64_mul8_eq _ hnwhEq]
                  have hFsp := array64_slice_split C.fStackPtr fW (C.n * whBV.toNat)
                    (C.n * w0BV.toNat) hF2Bd
                  rw [hf0Ptr] at hFsp
                  let fMainW := fW.take (C.n * whBV.toNat)
                  let f0W0 := (fW.drop (C.n * whBV.toNat)).take (C.n * w0BV.toNat)
                  let fRestW := fW.drop (C.n * whBV.toNat + C.n * w0BV.toNat)
                  have hfMainL : fMainW.length = C.n * whBV.toNat := by
                    simp only [fMainW, List.length_take]; omega
                  have hf0L0 : f0W0.length = C.n * w0BV.toNat := by
                    simp only [f0W0, List.length_take, List.length_drop]; omega
                  have hfRestL : fRestW.length = C.fLen - (C.n * whBV.toNat + C.n * w0BV.toNat) :=
                    by simp only [fRestW, List.length_drop, h13]
                  let Rcomp : Mem 64 → Prop :=
                    array64 C.fStackPtr fMainW ⋆
                      array64 (C.fStackPtr +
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
                      refine call_compose_filter hComp C.hnMax (by dsimp only; omega) (by omega)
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
                          (len := C.n * w0BV.toNat) fM' f0W' fRestW hfM' (by omega)
                        rw [hf0Ptr] at hFJ
                        refine ⟨len', spc1Ws, smallW'', k012W', extW', araW', arivW', sxW, snW,
                          sigW, maskW, rnW, wW', tmpW, normsW, fM' ++ f0W' ++ fRestW, tailW, hspcL,
                          by omega, by omega, by omega, by omega, by omega, h5, h6, h7, h8, h9, hw',
                          h11, h12,
                          by simp only [List.length_append, hfM', hf0L', hf0L0, hfRestL]; omega,
                          h14, ?_⟩
                        rw [← hFJ]; exact sep_cast hmF (by dsimp only [Rbase]; fperm)
                      cases okC
                      · sym => fsteps; tactic =>
                          exact buildSplitState_to_state (hJoinF wW fMainW m4 h10 hfMainL
                            (sep_cast hm4 (by dsimp only [Rcomp]; fperm)))
                      · sym => fstep; tactic =>
                          exact build_ar8_ms_loop_wp C.hnMax harQLe hmu16 hfmEq hw0Eq hwhEq
                            (by omega) (by omega) h7 h8 (by rw [h10]; unfold BuildCtx.n; omega)
                            hfMainL (by dsimp only; rw [hf0L', hf0L0]; rfl)
                            (sep_cast hm4 (by dsimp only [Rcomp]; fperm))
                            fun iV wW' fM' mF hw' hfM' hmF =>
                              hJm iV filtMBV mF (by dsimp only [filtMBV]; omega) hfmMc
                                (fun mCap hmC => by dsimp only [filtMBV]; omega)
                                (hJoinF wW' fM' mF (by omega) (by omega) hmF)
          · fsteps_nogrp
            · tactic =>
              have hsub := bv64_sub_small (a := (32 : BitVec 64)) (b := C.arQBV)
                (by change C.arQBV.toNat ≤ 32; omega)
              have h32 : (32 : BitVec 64).toNat = 32 := rfl
              have hadd := bv64_add_small (a := mu0) (b := C.arQBV) (by omega)
              rw [h32] at hsub; omega
      · fsteps_nogrp; all_goals tactic => have h16 : (16 : BitVec 64).toNat = 16 := rfl; omega

/-! ## 9. Branch 5: `MS_012` / `MS1_012` (`buildMs012Sub`) -/

private theorem pack_mdm_lo8 {mBV degBV isMs1 : BitVec 64} (hm : mBV.toNat ≤ 32) :
    ((mBV ||| (degBV <<< (8 : Nat)) ||| (isMs1 <<< (16 : Nat))) &&& 255#64).toNat =
      mBV.toNat := by
  have h1 : (mBV ||| (degBV <<< (8 : Nat)) ||| (isMs1 <<< (16 : Nat))) &&& 255#64 = mBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      bv64_mask8_bit i hi]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega]
    · simp [h8, bv64_bit_zero_of_lt mBV 8 i hi (by omega) (by omega)]
  exact congrArg BitVec.toNat h1

private theorem pack_n_and_m {nBV mBV : BitVec 64}
    (hn : nBV.toNat < 2 ^ 32) (hm : mBV.toNat ≤ 32) :
    ((nBV ||| (mBV <<< (32 : Nat))) &&& 0xFFFFFFFF#64).toNat = nBV.toNat ∧
    ((nBV ||| (mBV <<< (32 : Nat))) >>> 32#64).toNat = mBV.toNat := by
  have h1 : (nBV ||| (mBV <<< (32 : Nat))) &&& 0xFFFFFFFF#64 = nBV := by
    ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      bv64_mask32_bit i hi]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, bv64_bit_zero_of_lt nBV 32 i hi hn (by omega)]
  have h2 : (nBV ||| (mBV <<< (32 : Nat))) >>> (32 : Nat) = mBV := by
    ext i hi; simp only [BitVec.getElem_ushiftRight]
    by_cases h32 : 32 + i < 64
    · rw [BitVec.getLsbD_eq_getElem h32]
      simp [BitVec.getElem_or, BitVec.getElem_shiftLeft,
        bv64_bit_zero_of_lt nBV 32 (32 + i) h32 hn (by omega), show ¬(32 + i < 32) by omega]
    · have hfl : (nBV ||| (mBV <<< (32 : Nat))).getLsbD (32 + i) = false := by
        change (nBV ||| (mBV <<< (32 : Nat))).toNat.testBit (32 + i) = false
        exact nat_testBit_false_of_lt
          (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hfl, bv64_bit_zero_of_lt mBV 32 i hi (by omega) (by omega)]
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
      · fjump; tactic => exact ⟨by change 0 ≤ C.n; omega, wW, h10, hm0⟩
      · ftactic =>
        rename_i mi ihi hiLe wW1 hw1L hmi
        sym =>
          fsteps_nogrp
          · tactic => have hiInc := bv64_add1_toNat i (by omega); rw [hiInc]; omega
          · tactic =>
            have hiInc := bv64_add1_toNat i (by omega); rename_i pkW _ hpkW hmW
            exact ⟨by rw [hiInc]; omega, pkW, by omega, sep_cast hmW (by fperm)⟩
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
  have hblkInc := bv64_add1_toNat blk (by omega)
  sym =>
    fjoin_same (fun (_ : BitVec 64) => True)
    · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
      · fsteps_nogrp
        floop_inv (inv := fun (kf, _, _, ()) mkf => mkf = m1 ∧ kf.toNat ≤ 32)
          (μ := fun (kf, _, _, ()) => 32 - kf.toNat)
        · fjump; tactic => exact ⟨rfl, by change 0 ≤ 32; omega⟩
        · ftactic =>
          rename_i ihkf hkfLe; sym =>
            fsteps_nogrp
            · ftactic =>
              have hkfLt : kf.toNat < 32 := by assumption
              have hkfInc := bv64_add1_toNat kf (by omega)
              sym =>
                fsteps_nogrp
                floop_inv (inv := fun (_, t, ()) mt => mt = m1 ∧ t.toNat ≤ LBV.toNat)
                  (μ := fun (_, t, ()) => LBV.toNat - t.toNat)
                · fjump; tactic => exact ⟨rfl, by change 0 ≤ LBV.toNat; omega⟩
                · ftactic =>
                  rename_i iht htLe; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have htLt : t.toNat < LBV.toNat := by assumption
                      have htInc := bv64_add1_toNat t (by omega)
                      sym =>
                        fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                        · fcall hSinCos; fsteps_nogrp
                          · tactic => rw [htInc]; omega
                          · tactic => exact ⟨rfl, by rw [htInc]; omega⟩
                        · fsteps_nogrp; all_goals tactic => trivial
                    · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                      · fsteps_nogrp
                        · tactic => rw [hkfInc]; omega
                        · tactic => exact ⟨rfl, by rw [hkfInc]; omega⟩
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
        have hsub : (ns >>> (1 : Nat) - (1 : BitVec 64)).toNat = ns.toNat / 2 - 1 := by
          rw [bv64_sub_small (by omega), hmid, h1]
        sym => fsteps_nogrp; tactic => trivial

private theorem build_ms_blk_c_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSinCos : Γ.Has "bwen_sc_sin_cos" bwenScSinCosSpec)
    (hSort : Γ.Has "bwen_sc_sort_f64" bwenScSortF64Spec)
    {nBV pBV mBV xInPtr sxPtr snPtr normsPtr maskPtr LBV snMax : BitVec 64}
    {Jblk : Tup Cont [[i64, i64, f64, f64, f64, f64, f64, f64, i64]]}
    {qw0 qw1 qw2 sb0 sb1 sb2 blk kerPtr fkPtr wkPtr iEnd : BitVec 64}
    {xWs sxW snW normsW maskW kerW fkW wkW : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hn1 : 1 ≤ nBV.toNat) (hnMax : nBV.toNat ≤ bwenMaxDim)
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
  unfold buildMsBlkCLoopSub
  unfold bwenMaxDim at hnMax hpMax
  have h1 : (1 : BitVec 64).toNat = 1 := rfl; have h32 : (32 : BitVec 64).toNat = 32 := rfl
  sym =>
    fjoin_same (fun (ns : BitVec 64) => ns.toNat = min pBV.toNat 32)
    · ftactic =>
      rename_i ns hns
      have hns1 : 1 ≤ ns.toNat := by omega
      have hnsNe : ns ≠ 0#64 := fun h => by rw [h] at hns1; exact absurd hns1 (by decide)
      sym =>
        fsteps_nogrp
        fjoin_same (fun (st : BitVec 64) =>
          st.toNat = if ns.toNat < pBV.toNat then pBV.toNat / ns.toNat else 1)
        · ftactic =>
          rename_i st hst
          sym =>
            fsteps_nogrp
            floop_inv (inv := fun (_, c, ()) mc => c.toNat ≤ ns.toNat ∧
                ∃ nW1 : List (BitVec 64), nW1.length = 2 * pBV.toNat ∧
                  (array64 normsPtr nW1 ⋆ array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆
                    array64 maskPtr maskW ⋆ array64 xInPtr xWs ⋆
                    (array64 kerPtr kerW ⋆ array64 sxPtr sxW ⋆ array64 snPtr snW ⋆ R)) mc)
              (μ := fun (_, c, ()) => ns.toNat - c.toNat)
            · fjump; tactic =>
                exact ⟨by change 0 ≤ ns.toNat; omega, normsW, hnW0L, sep_cast hm (by fperm)⟩
            · ftactic =>
              rename_i mc ihc hcLe nW1 hnW1L hmc
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hcLt : c.toNat < ns.toNat := by assumption
                  have hcInc := bv64_add1_toNat c (by omega)
                  have hcolLt := stride_col_lt hns1 (by omega) hst hcLt
                  obtain ⟨xjWs, Fx, hxjL, hXsp⟩ := array64_col_focus (base := xInPtr) (xs := xWs)
                    (cBV := c) (stBV := st) (nBV := nBV) hcolLt rfl (by unfold bwenMaxDim; omega)
                    (by unfold bwenMaxDim; omega) (by omega)
                  let xjPtr := xInPtr + c * st * nBV * 8
                  let Rc : Mem 64 → Prop :=
                    Fx ⋆ (array64 kerPtr kerW ⋆ array64 sxPtr sxW ⋆ array64 snPtr snW ⋆ R)
                  have hmc' : (array64 normsPtr nW1 ⋆ array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆
                      array64 maskPtr maskW ⋆ array64 xjPtr xjWs ⋆ Rc) mc := by
                    rw [hXsp] at hmc; exact sep_cast hmc (by dsimp only [Rc, xjPtr]; fperm)
                  clear hmc
                  sym =>
                    fsteps_nogrp
                    floop_inv (inv := fun (i2, _, ()) mi2 => mi2 = mc ∧ i2.toNat ≤ nBV.toNat)
                      (μ := fun (i2, _, ()) => nBV.toNat - i2.toNat)
                    · fjump; tactic => exact ⟨rfl, by change 0 ≤ nBV.toNat; omega⟩
                    · ftactic =>
                      rename_i ihi2 hi2Le
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hi2Lt : i2.toNat < nBV.toNat := by assumption
                          have hi2Inc := bv64_add1_toNat i2 (by omega)
                          have hi2Bd := Nat.mul_le_mul (by omega : i2.toNat ≤ 1048576)
                            (by omega : LBV.toNat ≤ 65)
                          obtain ⟨rowWs, Fr, hrowL, hRfk, _⟩ := array64_row_focus (base := fkPtr)
                            (xs := fkW) (iBV := i2) (wBV := LBV) (n := nBV.toNat) (w := LBV.toNat)
                            hi2Lt rfl (by omega) (by omega)
                          let rowPtr := fkPtr + i2 * LBV * 8
                          have hmcR : (array64 rowPtr rowWs ⋆ array64 xjPtr xjWs ⋆
                              array64 wkPtr wkW ⋆ array64 maskPtr maskW ⋆
                              array64 normsPtr nW1 ⋆ (Fr ⋆ Rc)) mc := by
                            rw [hRfk] at hmc'; exact sep_cast hmc' (by dsimp only [rowPtr]; fperm)
                          clear hmc'
                          sym =>
                            fjoin_same (fun (j0 : BitVec 64) =>
                              j0.toNat = if mBV.toNat < i2.toNat then i2.toNat - mBV.toNat else 0)
                            · ftactic =>
                              rename_i j0 hj0
                              sym =>
                                fsteps_nogrp
                                fjoin_same (fun (j1 : BitVec 64) =>
                                  j1.toNat = min nBV.toNat (i2.toNat + mBV.toNat + 1))
                                · ftactic =>
                                  rename_i j1 hj1
                                  have hj0Lo : i2.toNat ≤ j0.toNat + mBV.toNat := by
                                    split at hj0 <;> omega
                                  have hj0Le1 : j0.toNat ≤ j1.toNat := by split at hj0 <;> omega
                                  sym =>
                                    fsteps_nogrp
                                    floop_inv (inv := fun (_, cc, ()) mcc =>
                                        mcc = mc ∧ j0.toNat ≤ cc.toNat ∧ cc.toNat ≤ j1.toNat)
                                      (μ := fun (_, cc, ()) => j1.toNat - cc.toNat)
                                    · fjump; tactic => exact ⟨rfl, Nat.le_refl _, hj0Le1⟩
                                    · ftactic =>
                                      rename_i ihcc hccGe hccLe
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hccLt : cc.toNat < j1.toNat := by assumption
                                          have hccLtN : cc.toNat < xjWs.length := by
                                            rw [hxjL]; omega
                                          have hccInc := bv64_add1_toNat cc (by omega)
                                          have hccM : (cc + mBV - i2).toNat =
                                              cc.toNat + mBV.toNat - i2.toNat := by
                                            have ha := bv64_add_small (a := cc) (b := mBV)
                                              (by omega)
                                            rw [bv64_sub_small (by rw [ha]; omega), ha]
                                          have hccMLt : (cc + mBV - i2).toNat < rowWs.length := by
                                            rw [hccM, hrowL, hLEq]; omega
                                          sym =>
                                            fsteps_nogrp
                                            · tactic => rw [hccInc]; omega
                                            · tactic =>
                                              exact ⟨rfl, by rw [hccInc]; omega,
                                                by rw [hccInc]; omega⟩
                                        · tactic => rw [hi2Inc]; omega
                                        · tactic => exact ⟨rfl, by rw [hi2Inc]; omega⟩
                                · fsteps_nogrp; all_goals tactic =>
                                    have h1a := bv64_add_small (a := i2) (b := mBV) (by omega)
                                    have h2a := bv64_add1_toNat (i2 + mBV) (by rw [h1a]; omega)
                                    omega
                            · fsteps_nogrp
                              · tactic => rw [bv64_sub_small (by omega), ite_eq_left (by omega)]
                              · tactic => rw [ite_eq_right (by omega)]; rfl
                        · tactic => rw [hcInc]; omega
                        · tactic =>
                          rename_i pkN _ hpkN hmN
                          refine ⟨by rw [hcInc]; omega, pkN, by omega, ?_⟩
                          rw [hXsp]; exact sep_cast hmN (by dsimp only [Rc, xjPtr]; fperm)
                · ftactic =>
                  exact build_ms_blk_post_c_wp hSinCos hSort (normsW := nW1)
                    (R := array64 wkPtr wkW ⋆ array64 fkPtr fkW ⋆ array64 maskPtr maskW ⋆
                      array64 xInPtr xWs ⋆ R) (by omega) hblkLt hns1
                    (by dsimp only; omega) (by dsimp only; unfold bwenMaxDim; omega) hsxL hsnL hkerL
                    (sep_cast hmc (by fperm))
                    fun kfV q0 q1 q2 s0 s1 s2 blk' nW' mF hblk' hnW' hmF =>
                      hJblk _ kfV q0 q1 q2 s0 s1 s2 blk' nW' mF hblk' (by omega)
                        (sep_cast hmF (by fperm))
        · fsteps_nogrp
          · tactic => rw [BitVec.toNat_udiv, ite_eq_left (by omega)]
          · tactic => rw [ite_eq_right (by omega)]; exact h1
    · fsteps_nogrp; all_goals tactic => omega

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
  unfold buildMsBlkBodySub
  have hnDef : C.n = C.nBV.toNat := rfl
  have hpDef : C.p = C.pBV.toNat := rfl
  have hn1 := C.hn1; have hnMax := C.hnMax; have hp1 := C.hp1; have hpMax := C.hpMax
  have hmLe := C.hmLe; unfold bwenMaxDim at hnMax hpMax
  rcases hSt with ⟨len', spc1Ws, smallW, k012W, extW, araW, arivW, sxW, snW, sigW, maskW, rnW,
    wW, tmpW, normsW, fW, tailW, hspcL, h0, h1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, hm⟩
  have hLMax : LBV.toNat ≤ C.wMax := by unfold BuildCtx.wMax BuildCtx.mc; omega
  have hnLBd : C.n * LBV.toNat ≤ 1048576 * 65 := Nat.mul_le_mul hnMax (by omega)
  have hblkLBd := Nat.mul_le_mul (by omega : blk.toNat ≤ 2) (by omega : LBV.toNat ≤ 65)
  have hnL : (C.nBV * LBV).toNat = C.n * LBV.toNat :=
    bv64_mul_small (by rw [← hnDef]; omega)
  have hblknLBd := Nat.mul_le_mul (by omega : blk.toNat ≤ 2) hnLBd
  have hblknBd := Nat.mul_le_mul (by omega : blk.toNat ≤ 2) hnMax
  have hFkLe : 3 * (C.n * LBV.toNat) ≤ fW.length := by
    rw [h13]; unfold BuildCtx.fLen; rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left C.n hLMax)
  obtain ⟨kerW, Fk, hkerL, hKsp, _⟩ :=
    array64_row_focus (base := C.k012Ptr) (xs := k012W) (iBV := blk) (wBV := LBV)
      (n := 3) (w := LBV.toNat) hblkLt rfl (by omega) (by omega)
  obtain ⟨fkW0, Ff, hfkL0, hFsp, hFjoin⟩ :=
    array64_row_focus (base := C.fStackPtr) (xs := fW) (iBV := blk) (wBV := C.nBV * LBV)
      (n := 3) (w := C.n * LBV.toNat) hblkLt hnL (by omega) hFkLe
  obtain ⟨wkW0, Fw, hwkL0, hWsp, hWjoin⟩ :=
    array64_row_focus (base := C.wStackPtr) (xs := wW) (iBV := blk) (wBV := C.nBV)
      (n := 3) (w := C.n) hblkLt rfl (by rw [hnDef]; omega) (by omega)
  let kerPtr := C.k012Ptr + blk * LBV * 8
  let fkPtr := C.fStackPtr + blk * (C.nBV * LBV) * 8
  let wkPtr := C.wStackPtr + blk * C.nBV * 8
  have hPsp := array64_slice_split C.probPtr C.pws 8 (C.n * C.p)
    (by have := C.hpLen; rw [← hnDef, ← hpDef] at this; omega)
  rw [← C.hxInPtr] at hPsp
  let xWs := (C.pws.drop 8).take (C.n * C.p)
  have hxL : xWs.length = C.n * C.p := by
    have := C.hpLen; simp only [xWs, List.length_take, List.length_drop]
    rw [← hnDef, ← hpDef] at this; omega
  let Rrest : Mem 64 → Prop :=
    array64 C.probPtr (C.pws.take 8) ⋆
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
      by omega, h11, hn', by omega, h14, ?_⟩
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
        (by omega) (by rw [hfkL0, hLEq, ← hnDef]; exact Nat.le_refl _) hmComp
        fun okC fkW' m1 hfkL' hm1 => ?_
      cases okC
      · sym => fsteps; tactic =>
          exact buildSplitState_to_state
            (hRejoin smallW fkW' wkW0 normsW m1 h0 (by omega) hwkL0 h12 (sep_cast hm1 (by fperm)))
      · have hpk := pack_n_and_m (nBV := C.nBV) (mBV := C.mBV) (by omega) hmLe
        sym =>
          fsteps_nogrp; ftactic =>
            refine call_colored_var hCVar C.hnMax hpk.1 hpk.2 (fws := fkW') (sws := sigW)
              (rws := rnW) (vws := wkW0) (tws := smallW)
              (R := array64 kerPtr kerW ⋆ array64 C.extPtr extW ⋆ array64 C.normsPtr normsW ⋆
                array64 C.sxPtr sxW ⋆ array64 C.snPtr snW ⋆ array64 C.maskPtr maskW ⋆
                array64 C.xInPtr xWs ⋆ Rrest)
              (by rw [hfkL', hfkL0, hLEq, ← hnDef]; exact Nat.le_refl _)
              (by rw [h7]; exact Nat.le_refl _) (by rw [h9]; exact Nat.le_refl _)
              (by rw [hwkL0]; exact Nat.le_refl _) (by rw [h0]; omega) (sep_cast hm1 (by fperm))
              fun okV wkW' smW' m2 hwkL' hsmL' hm2 => ?_
            cases okV
            · sym => fsteps; tactic =>
                exact buildSplitState_to_state
                  (hRejoin smW' fkW' wkW' normsW m2 (by omega) (by omega) (by omega) h12
                    (sep_cast hm2 (by fperm)))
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
                · fjump; tactic => exact ⟨by change 0 ≤ C.n; omega, wkW', by omega, hm2L⟩
                · ftactic =>
                  rename_i mi ihi hiLe wkW1 hwk1L hmi
                  sym =>
                    fsteps_nogrp
                    · tactic => have hiInc := bv64_add1_toNat i (by omega); rw [hiInc]; omega
                    · tactic =>
                      have hiInc := bv64_add1_toNat i (by omega); rename_i pkW _ hpkW hmW
                      exact ⟨by rw [hiInc]; omega, pkW, by omega, sep_cast hmW (by fperm)⟩
                    · tactic =>
                      exact build_ms_blk_c_loop_wp hSinCos hSort (R := Rinv) hn1 C.hnMax
                        hp1 C.hpMax hmLe hLEq hblkLt hxL h5 h6 h12 h8 hkerL
                        (by rw [hfkL', hfkL0]; exact rfl) hwk1L
                        (sep_cast hmi (by dsimp only [Rpost]; fperm))
                        fun iV kfV q0 q1 q2 s0 s1 s2 blk' nW' mF hblk' hnW' hmF =>
                          hJblk iV kfV q0 q1 q2 s0 s1 s2 blk' mF hblk'
                            (hRejoin smW' fkW' wkW1 nW' mF (by omega) (by omega) hwk1L
                              (by omega) (sep_cast hmF (by dsimp only [Rinv]; fperm)))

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
    · fjump; tactic => exact ⟨by change 0 ≤ 3; omega, hSt⟩
    · ftactic =>
      rename_i mb ihb hblkLe hStB; sym =>
        fstep; fstep
        · ftactic =>
          have hblkLt : blk.toNat < 3 := by assumption
          exact build_ms_blk_body_wp hSinCos hSort hComp hCVar C hLEq hblkLt hStB hQ
            fun iV kfV q0 q1 q2 s0 s1 s2 blk' mF hblk' hStF =>
              ihb (iV, kfV, q0, q1, q2, s0, s1, s2, blk', ()) mF
                (by dsimp only at *; omega) ⟨by dsimp only at *; omega, hStF⟩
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
  unfold buildMs012Sub
  have hnDef : C.n = C.nBV.toNat := rfl
  have hn1 := C.hn1; have hnMax := C.hnMax; have hmLe := C.hmLe; unfold bwenMaxDim at hnMax
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have h32 : (32 : BitVec 64).toNat = 32 := rfl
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
                (by rw [h1']; omega) (by rw [h0]; omega)
                (sep_cast hm (by dsimp only [Rbase]; fperm))
                fun okD k012W' smW' m1 hkL' hsmL' hm1 => ?_
              cases okD
              · sym => fsteps; tactic =>
                  exact buildSplitState_to_state
                    (hmkSt smW' k012W' extW snW m1 (by omega) (by omega) h2 h6
                      (sep_cast hm1 (by fperm)))
              · sym =>
                fstep; ftactic =>
                  refine call_edge_extrap hExtrap C.hnMax C.hgridIn (ows := extW) (sws := smW')
                    (R := array64 C.k012Ptr k012W' ⋆ array64 C.snPtr snW ⋆
                      array64 C.rnPtr rnW ⋆ Rbase)
                    (by rw [h2]; omega) (by omega)
                    (sep_cast hm1 (by fperm)) fun okE extW' smW'' m2 hextL' hsmL'' hm2 => ?_
                  cases okE
                  · sym => fsteps; tactic =>
                      exact buildSplitState_to_state
                        (hmkSt smW'' k012W' extW' snW m2 (by omega) (by omega) (by omega) h6
                          (sep_cast hm2 (by fperm)))
                  · have h2m : ((2 : BitVec 64) * C.mBV).toNat = 2 * C.mBV.toNat :=
                      bv64_mul_small (by change 2 * C.mBV.toNat < 2 ^ 64; omega)
                    have hLEq := bv64_two_mul_add1 (x := C.mBV) (by omega)
                    have hnm1 : (C.nBV - (1 : BitVec 64)).toNat = C.n - 1 :=
                      bv64_sub_small (by omega)
                    let Rsn : Mem 64 → Prop :=
                      array64 C.extPtr extW' ⋆ array64 C.scrPtr smW'' ⋆
                        array64 C.cfgPtr C.cws ⋆ array64 C.k012Ptr k012W' ⋆ Rbase
                    sym =>
                      fsteps_nogrp
                      floop_inv (inv := fun (_, kf, ()) mkf => kf.toNat ≤ 32 ∧
                          ∃ snW1 : List (BitVec 64), snW1.length = 384 ∧
                            (array64 C.snPtr snW1 ⋆ array64 C.rnPtr rnW ⋆ Rsn) mkf)
                        (μ := fun (_, kf, ()) => 32 - kf.toNat)
                      · fjump; tactic =>
                          exact ⟨by change 0 ≤ 32; omega, snW, h6,
                            sep_cast hm2 (by dsimp only [Rsn]; fperm)⟩
                      · ftactic =>
                        rename_i mkf ihkf hkfLe snW1 hsn1L hmkf
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hkfLt : kf.toNat < 32 := by assumption
                            have hkfInc := bv64_add1_toNat kf (by omega)
                            sym =>
                              fsteps_nogrp
                              fjoin_same (fun (lmax : BitVec 64) =>
                                lmax.toNat < C.n ∧ lmax.toNat ≤ 64)
                              · ftactic =>
                                rename_i lmax hlmaxN hlmax64
                                sym =>
                                  fsteps_nogrp
                                  floop_inv (inv := fun (_, lag, ()) mlag =>
                                      mlag = mkf ∧ 1 ≤ lag.toNat ∧ lag.toNat ≤ lmax.toNat + 1)
                                    (μ := fun (_, lag, ()) => lmax.toNat + 1 - lag.toNat)
                                  · fjump; tactic => exact ⟨rfl, by omega, by omega⟩
                                  · ftactic =>
                                    rename_i ihlag hlag1 hlagLe
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hlagLeM : lag.toNat ≤ lmax.toNat := by assumption
                                        have hlagInc := bv64_add1_toNat lag (by omega)
                                        sym =>
                                          fsteps_nogrp; fcall hSinCos; fsteps_nogrp
                                          · tactic => rw [hlagInc]; omega
                                          · tactic =>
                                            exact ⟨rfl, by rw [hlagInc]; omega,
                                              by rw [hlagInc]; omega⟩
                                      · fjoin_same (fun (_ : BitVec 64) => True)
                                        · fsteps_nogrp; fjoin_same (fun (_ : BitVec 64) => True)
                                          · fsteps_nogrp
                                            · tactic => rw [hkfInc]; omega
                                            · tactic =>
                                              rename_i pkSn _ hpkSn hmSn _ _
                                              exact ⟨by rw [hkfInc]; omega, pkSn, by omega,
                                                sep_cast hmSn (by fperm)⟩
                                          · fsteps_nogrp; all_goals tactic => trivial
                                        · fsteps_nogrp; all_goals tactic => trivial
                              · fsteps_nogrp; all_goals tactic => omega
                          · tactic =>
                            exact build_ms_blk_loop_wp hSinCos hSort hComp hCVar C hLEq
                              (hmkSt smW'' k012W' extW' snW1 mkf (by omega) (by omega) (by omega)
                                hsn1L (sep_cast hmkf (by dsimp only [Rsn]; fperm))) hQ hJm
        · fsteps_nogrp
          · ftactic =>
            have hgNe : C.gridIn ≠ 0#64 := by assumption
            have hn2 : (2 : BitVec 64).toNat ≤ C.nBV.toNat := by assumption
            have h2n : (2 : BitVec 64).toNat = 2 := rfl
            obtain ⟨off, hoffBd, hgp⟩ := C.hgridIn hgNe
            have hCsp := array64_slice_split C.cfgPtr C.cws off C.n hoffBd; rw [← hgp] at hCsp
            have hgLen : 2 ≤ ((C.cws.drop off).take C.n).length := by
              simp only [List.length_take, List.length_drop]; omega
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
  unfold buildAr8Sub
  have hn1 := C.hn1; have hnMax := C.hnMax; have harQLe := C.harQLe
  have harQLtN : C.arQBV.toNat < C.nBV.toNat := by
    by_cases h : 1 < C.nBV.toNat
    · exact C.harQLtN h
    · have := C.harQZeroIfN1 (by omega); omega
  unfold bwenMaxDim at hnMax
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
  refine call_ar_ld hAR (by rw [h9]; unfold BuildCtx.n; omega) (by rw [h3]; omega)
    (by rw [h4]; omega) hmAR fun ok araW' arivW' m1 haraL' harivL' hm1 => ?_
  have hPack : ∀ (wW' fW' : List (BitVec 64)) (mF : Mem 64),
      wW'.length = 3 * C.n → fW'.length = C.fLen →
      (array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
       array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
       array64 C.wStackPtr wW' ⋆ array64 C.fStackPtr fW' ⋆ Rloc) mF → BuildSplitState C mF :=
    fun wW' fW' mF hw' hf' hmF =>
      ⟨len', spc1Ws, smallW, k012W, extW, araW', arivW', sxW, snW, sigW, maskW, rnW, wW', tmpW,
        normsW, fW', tailW, hspcL, h0, h1, h2, by omega, by omega, h5, h6, h7, h8, h9, hw',
        h11, h12, hf', h14, sep_cast hmF (by dsimp only [Rloc]; fperm)⟩
  have hm1Flat : (array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆
      array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
      array64 C.wStackPtr wW ⋆ array64 C.fStackPtr fW ⋆ Rloc) m1 := sep_cast hm1 (by fperm)
  cases ok
  · sym => fsteps; tactic => exact buildSplitState_to_state (hPack wW fW m1 h10 h13 hm1Flat)
  · have hwEq := bv64_two_mul_add1 (x := C.arQBV) (by omega)
    let wNat := 2 * C.arQBV.toNat + 1
    have hwLeMax : wNat ≤ C.wMax := by unfold wNat BuildCtx.wMax BuildCtx.mc; omega
    have hfGe : C.n * wNat ≤ C.fLen := by
      unfold BuildCtx.fLen; have h1 := Nat.mul_le_mul_left C.n hwLeMax
      have h2 := Nat.le_mul_of_pos_left (C.n * C.wMax) (by omega : 0 < 3)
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
      · fjump; tactic => exact ⟨by change 0 ≤ C.n; omega, wW, fW, h10, h13, hm1Flat⟩
      · ftactic =>
        rename_i mi ihi hiLe wW1 fW1 hw1L hf1L hmi
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hiLt : i.toNat < C.n := by assumption
            have hiInc := bv64_add1_toNat i (by omega)
            have hiwBd :=
              Nat.mul_le_mul (by omega : i.toNat ≤ 1048576) (by unfold wNat; omega : wNat ≤ 17)
            obtain ⟨rowWs0, Ff, hrowL0, hFsp, hFjoin⟩ := array64_row_focus (base := C.fStackPtr)
              (xs := fW1) (iBV := i) (wBV := (2 : BitVec 64) * C.arQBV + (1 : BitVec 64))
              (n := C.n) (w := wNat) hiLt hwEq (by omega) (by omega)
            let rowPtr := C.fStackPtr + i * ((2 : BitVec 64) * C.arQBV + (1 : BitVec 64)) * 8
            have hmi' : (array64 rowPtr rowWs0 ⋆ array64 C.arAPtr araW' ⋆
                array64 C.arIvPtr arivW' ⋆ array64 C.rnPtr rnW ⋆ array64 C.sigEffPtr sigW ⋆
                array64 C.maskPtr maskW ⋆ array64 C.wStackPtr wW1 ⋆ (Ff ⋆ Rloc)) mi := by
              rw [hFsp] at hmi; exact sep_cast hmi (by dsimp only [rowPtr]; fperm)
            clear hmi
            sym =>
              fsteps_nogrp
              floop_inv (inv := fun (t, ()) mt => t.toNat ≤ wNat ∧
                  ∃ rowWs : List (BitVec 64), rowWs.length = wNat ∧
                    (array64 rowPtr rowWs ⋆ array64 C.arAPtr araW' ⋆ array64 C.arIvPtr arivW' ⋆
                     array64 C.rnPtr rnW ⋆ array64 C.sigEffPtr sigW ⋆ array64 C.maskPtr maskW ⋆
                     array64 C.wStackPtr wW1 ⋆ (Ff ⋆ Rloc)) mt)
                (μ := fun (t, ()) => wNat - t.toNat)
              · fjump; tactic => exact ⟨by change 0 ≤ wNat; omega, rowWs0, hrowL0, hmi'⟩
              · ftactic =>
                rename_i mt iht htLe rowWs hrowL hmt
                sym =>
                  fsteps_nogrp
                  · tactic =>
                    have h := bv64_add1_toNat t (by unfold wNat at *; omega); rw [h]; omega
                  · tactic =>
                    have h := bv64_add1_toNat t (by unfold wNat at *; omega)
                    refine ⟨by rw [h]; omega, _, ?_, sep_cast (by assumption) (by fperm)⟩; omega
                  · fjoin_same (fun (ord : BitVec 64) =>
                      ord.toNat ≤ i.toNat ∧ ord.toNat ≤ C.arQBV.toNat)
                    · ftactic =>
                      rename_i ord hordI hordQ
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
                            exact ⟨by change 1 ≤ 1; omega, by change 1 ≤ ord.toNat + 1; omega,
                              pkRow, by omega, sep_cast hmRow (by fperm)⟩
                        · ftactic =>
                          rename_i mj ihj hj1 hjLe rowWs2 hrowL2 hmj
                          sym =>
                            fsteps_nogrp
                            · tactic => have h := bv64_add1_toNat j (by omega); rw [h]; omega
                            · tactic =>
                              have h := bv64_add1_toNat j (by omega); rename_i pkJ _ hpkJ hmJ
                              exact ⟨by rw [h]; omega, by rw [h]; omega, pkJ, by omega,
                                sep_cast hmJ (by fperm)⟩
                            · tactic => rw [hiInc]; omega
                            · tactic =>
                              rename_i pkW _ hpkW hmW
                              obtain ⟨fW2, hf2L, hFJ⟩ := hFjoin rowWs2 hrowL2
                              refine ⟨by rw [hiInc]; omega, pkW, fW2, by omega, by omega, ?_⟩
                              rw [← hFJ]; exact sep_cast hmW (by dsimp only [rowPtr]; fperm)
                    · fsteps_nogrp; all_goals tactic => omega
          · tactic => exact hJm i mi (hPack wW1 fW1 mi hw1L hf1L hmi)

/-! ## 11. EXPORT 2 (`bwen_spectral_cond_apply_bytes`) Framing Helpers -/

public theorem bytes_split_at (p : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hlt : bs.length < 2 ^ 60) :
    bytes p bs = (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k)) := by
  have h1 := eq_append_At p (bs.take k) (bs.drop k) (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1; exact h1

public theorem bv64_spc1_max_toNat {nBV bc : BitVec 64}
    (hn : nBV.toNat ≤ bwenMaxDim) (hbc : bc.toNat ≤ 64) :
    ((64 : BitVec 64) + 2 * (bc + 1) * nBV * 8 + nBV * 8).toNat =
      64 + 2 * (bc.toNat + 1) * nBV.toNat * 8 + nBV.toNat * 8 := by
  unfold bwenMaxDim at hn; have hnw := Nat.mul_le_mul (by omega : 2 * (bc.toNat + 1) ≤ 130) hn
  simp only [BitVec.toNat_add, BitVec.toNat_mul, show (1 : BitVec 64).toNat = 1 from rfl,
    show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    show (64 : BitVec 64).toNat = 64 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : bc.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (bc.toNat + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (bc.toNat + 1) * nBV.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * (bc.toNat + 1) * nBV.toNat * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 64 + 2 * (bc.toNat + 1) * nBV.toNat * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : nBV.toNat * 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
public theorem bv64_scr_cap_toNat {nBV pBV mc : BitVec 64}
    (hn : nBV.toNat ≤ bwenMaxDim) (hp : pBV.toNat ≤ bwenMaxDim) (hmc : mc.toNat ≤ 32) :
    ((4096 : BitVec 64) + 3 * nBV * (2 * mc + 1) + 8 * nBV + 2 * pBV + 256).toNat =
      4096 + 3 * nBV.toNat * (2 * mc.toNat + 1) + 8 * nBV.toNat + 2 * pBV.toNat + 256 := by
  unfold bwenMaxDim at hn hp
  have hnw := Nat.mul_le_mul (by omega : 3 * nBV.toNat ≤ 3 * 1048576)
    (by omega : 2 * mc.toNat + 1 ≤ 65)
  simp only [BitVec.toNat_add, BitVec.toNat_mul, show (1 : BitVec 64).toNat = 1 from rfl,
    show (2 : BitVec 64).toNat = 2 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl, show (256 : BitVec 64).toNat = 256 from rfl,
    show (4096 : BitVec 64).toNat = 4096 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : 2 * mc.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * mc.toNat + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 3 * nBV.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 3 * nBV.toNat * (2 * mc.toNat + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4096 + 3 * nBV.toNat * (2 * mc.toNat + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * nBV.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega :
      4096 + 3 * nBV.toNat * (2 * mc.toNat + 1) + 8 * nBV.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * pBV.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega :
      4096 + 3 * nBV.toNat * (2 * mc.toNat + 1) + 8 * nBV.toNat + 2 * pBV.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
public theorem cond_work_focus5 {workPtr outBV spcMaxBV : BitVec 64} {wb : List UInt8}
    {outN spcN scrN : Nat}
    (hout : outBV.toNat = outN) (hspc : spcMaxBV.toNat = spcN) (hspc8 : spcN % 8 = 0)
    (hfit : outN + 8 + spcN + scrN * 8 ≤ wb.length) (hwb60 : wb.length < 2 ^ 60) :
    ∃ (outBs : List UInt8) (len0 : BitVec 64) (spc1Ws scrWs : List (BitVec 64))
      (F : Mem 64 → Prop), outBs.length = outN ∧ spc1Ws.length * 8 = spcN ∧ scrWs.length = scrN ∧
      bytes workPtr wb = (bytes workPtr outBs ⋆ cell64 (workPtr + outBV) len0 ⋆
        array64 (workPtr + outBV + (8 : BitVec 64)) spc1Ws ⋆
        array64 (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrWs ⋆ F) ∧
      ∀ (outBs' : List UInt8) (len' : BitVec 64) (spc1Bs' : List UInt8)
        (scrWs' : List (BitVec 64)),
        outBs'.length = outN → spc1Bs'.length = spcN → scrWs'.length = scrN →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take outN = outBs' ∧
          (wb'.drop outN).take 8 = bytes64 [len'] ∧ (wb'.drop (outN + 8)).take spcN = spc1Bs' ∧
          (bytes workPtr outBs' ⋆ cell64 (workPtr + outBV) len' ⋆
            bytes (workPtr + outBV + (8 : BitVec 64)) spc1Bs' ⋆
            array64 (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrWs' ⋆ F) =
          bytes workPtr wb' := by
  have houtEq : BitVec.ofNat 64 outN = outBV :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hout, Nat.mod_eq_of_lt (by omega)])
  have hspcEq : BitVec.ofNat 64 spcN = spcMaxBV :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hspc, Nat.mod_eq_of_lt (by omega)])
  have h8eq : (8#64 : BitVec 64) = (8 : BitVec 64) := rfl
  let outBs := wb.take outN; let lenBs := (wb.drop outN).take 8
  let spcBs := (wb.drop (outN + 8)).take spcN; let restBs := wb.drop (outN + 8 + spcN + scrN * 8)
  let scrBs := (wb.drop (outN + 8 + spcN)).take (scrN * 8)
  have hLs : lenBs.length = 8 ∧ spcBs.length = spcN ∧ scrBs.length = scrN * 8 := by
    simp only [lenBs, spcBs, scrBs, List.length_take, List.length_drop]; omega
  obtain ⟨lenWs, _, hlenW, hlenA⟩ :=
    bytes_mod8_to_array64 (p := workPtr + outBV) (bs := lenBs) (by omega) (by omega)
  rcases lenWs with _ | ⟨len0, _ | ⟨_, _⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlenW
  · omega
  · obtain ⟨spc1Ws, _, hspcW, hspcA⟩ := bytes_mod8_to_array64
      (p := workPtr + outBV + (8 : BitVec 64)) (bs := spcBs) (by omega) (by omega)
    obtain ⟨scrWs, _, hscrW, hscrA⟩ := bytes_mod8_to_array64
      (p := workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (bs := scrBs) (by omega) (by omega)
    rw [show array64 (workPtr + outBV) [len0] = cell64 (workPtr + outBV) len0 by
      simp only [array64_cons, array64_nil, sep_emp]] at hlenA
    let pRest := workPtr + outBV + (8 : BitVec 64) + spcMaxBV + BitVec.ofNat 64 (scrN * 8)
    refine ⟨outBs, len0, spc1Ws, scrWs, bytes pRest restBs,
      by simp only [outBs, List.length_take]; omega, by omega, by omega, ?_, ?_⟩
    · rw [bytes_split_at workPtr wb outN (by omega) hwb60, houtEq,
        bytes_split_at (workPtr + outBV) (wb.drop outN) 8 (by simp; omega) (by simp; omega),
        List.drop_drop, h8eq, bytes_split_at (workPtr + outBV + (8 : BitVec 64))
          (wb.drop (outN + 8)) spcN (by simp; omega) (by simp; omega), List.drop_drop, hspcEq,
        bytes_split_at (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (wb.drop (outN + 8 + spcN))
          (scrN * 8) (by simp; omega) (by simp; omega), List.drop_drop]
      change (bytes workPtr outBs ⋆ (bytes (workPtr + outBV) lenBs ⋆
        (bytes (workPtr + outBV + (8 : BitVec 64)) spcBs ⋆
          (bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrBs ⋆ bytes pRest restBs)))) = _
      rw [← hlenA, ← hspcA, ← hscrA]; fperm
    · intro outBs' len' spc1Bs' scrWs' ho' hs' hsc'
      let wb' := outBs' ++ bytes64 [len'] ++ spc1Bs' ++ bytes64 scrWs' ++ restBs
      have hlen1 : (bytes64 [len']).length = 8 := by rw [bytes64_length]; rfl
      have hlenS : (bytes64 scrWs').length = scrN * 8 := by rw [bytes64_length, hsc', Nat.mul_comm]
      have hrestL : restBs.length = wb.length - (outN + 8 + spcN + scrN * 8) := List.length_drop
      refine ⟨wb', by simp only [wb', List.length_append, ho', hlen1, hs', hlenS, hrestL]; omega,
        by simp only [wb', List.append_assoc]; exact List.take_left' ho',
        by simp only [wb', List.append_assoc]; rw [List.drop_left' ho', List.take_left' hlen1],
        by simp only [wb', List.append_assoc]
           rw [← List.drop_drop, List.drop_left' ho', List.drop_left' hlen1, List.take_left' hs'],
        ?_⟩
      have hcell' : cell64 (workPtr + outBV) len' = bytes (workPtr + outBV) (bytes64 [len']) := by
        rw [← array64_eq_bytes (workPtr + outBV) [len'] (by simp)]
        simp only [array64_cons, array64_nil, sep_emp]
      rw [hcell', array64_eq_bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) scrWs' (by omega)]
      have hJ : ∀ p (a b : List UInt8), a.length + b.length < 2 ^ 60 →
          (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b) = bytes p (a ++ b) :=
        fun p a b h => (eq_append_At p a b (by omega)).symm
      have hassoc : (bytes workPtr outBs' ⋆ bytes (workPtr + outBV) (bytes64 [len']) ⋆
          bytes (workPtr + outBV + (8 : BitVec 64)) spc1Bs' ⋆
          bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (bytes64 scrWs') ⋆
          bytes pRest restBs) = (bytes workPtr outBs' ⋆ (bytes (workPtr + outBV) (bytes64 [len']) ⋆
          (bytes (workPtr + outBV + (8 : BitVec 64)) spc1Bs' ⋆
            (bytes (workPtr + outBV + (8 : BitVec 64) + spcMaxBV) (bytes64 scrWs') ⋆
              bytes pRest restBs)))) := by fperm
      rw [hassoc, show pRest = workPtr + outBV + (8 : BitVec 64) + spcMaxBV +
          BitVec.ofNat 64 (bytes64 scrWs').length by rw [hlenS],
        hJ _ _ _ (by rw [hlenS, hrestL]; omega),
        show workPtr + outBV + (8 : BitVec 64) + spcMaxBV =
          workPtr + outBV + (8 : BitVec 64) + BitVec.ofNat 64 spc1Bs'.length by rw [hs', hspcEq],
        hJ _ _ _ (by rw [List.length_append, hs', hlenS, hrestL]; omega),
        show workPtr + outBV + (8 : BitVec 64) =
          workPtr + outBV + BitVec.ofNat 64 (bytes64 [len']).length by rw [hlen1, h8eq],
        hJ _ _ _ (by simp only [List.length_append, hlen1, hs', hlenS, hrestL]; omega),
        show workPtr + outBV = workPtr + BitVec.ofNat 64 outBs'.length by rw [ho', houtEq],
        hJ _ _ _ (by simp only [List.length_append, ho', hlen1, hs', hlenS, hrestL]; omega)]
      simp only [wb', List.append_assoc]
  · omega

end

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.BuilderEntryBranches
