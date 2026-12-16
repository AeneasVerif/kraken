/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ScreenTop`: WP Proof for `l0c1_screen_top` (`<= std3`)

Verifies `l0c1_screen_top` (`bwen_l0_card_checker.h:967-1026`), supporting both single-cut
`OP_SCREEN` (tag `11`) and zero-rescan `OP_RESCREEN_MU` (tag `12`):
1. Parses and validates `(mu, n_fix, tail_w)` from `cert_w`.
2. On `!is_rescr`: computes `(dual_fit, ct_hi)`, runs the `FIXED0`-skipping column scan with lazy
   `col_norm_ok` caching, `iv_dot_norm_f64`, and `l0c1_coord_conj_hi`, stores `tile_f64[0]`, and
   establishes `CachedDualBound` via `cachedDualBound_of_single_cut`.
3. On `is_rescr`: reuses the cached `CachedDualBound` from `l0c1ScreenTopSpec`'s precondition.
4. Composes `l0c1_eval_cj_top` and `l0c1_apply_screen_ops`, advances `st->cur_pos`, and restores
   `L0C1PoolInv` + `CachedDualBound` on the refined stack-top node.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTop

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Nat Micro-Kit, BitVec, Slicing, CS Enclosure, & Scan Invariant -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem n_mul8_lt64 {x : Nat} (h : x < 2 ^ 58) : 8 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (d_true rfl)) (d_true rfl)
private theorem n_le_align8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 : p + (p + 7) % 8 ≤ 8 * ((p + 7) / 8) + (p + 7) % 8 := by
    rw [Nat.div_add_mod]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (d_true rfl))) p
  rw [Nat.mul_comm] at h1; exact Nat.le_of_add_le_add_right h1

private theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

private theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (d_true rfl : 2 ^ 8 < 2 ^ 32))] at h1; exact h1

private theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun hab => h (by rw [hab])

private theorem bv64_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_mul_toNat_of_lt {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem f64Ge_zero_of_cmp {x : BitVec 64} (hF : f64IsFinite x = true)
    (hge : fcmpLeaf .ge .d x 0#64 = true) : 0 ≤ f64ValRat x := by
  have hz : f64IsFinite 0#64 = true := by decide
  have h := (fcmpLeaf_eq_rat_ge hF hz).mp hge
  rwa [f64ValRat_zero] at h

private theorem array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = _; rw [sep_emp]

private theorem array64_slice_ro {base : BitVec 64} {ws : List (BitVec 64)}
    {off len : Nat} {m : Mem 64} {Rw : Mem 64 → Prop}
    (hm : (array64 base ws ⋆ Rw) m) (hfit : off + len ≤ ws.length) :
    ∃ R', (array64 (base + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆ R') m := by
  rw [array64_split_at base ws off (Nat.le_trans (Nat.le_add_right _ _) hfit),
    array64_split_at (base + BitVec.ofNat 64 (8 * off)) (ws.drop off) len
      (List.length_drop ▸ Nat.le_sub_of_add_le' hfit)] at hm
  exact ⟨array64 base (ws.take off) ⋆
    array64 (base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len))
      ((ws.drop off).drop len) ⋆ Rw, fperm% hm⟩

private theorem scr_ptr_eq {base offBV : BitVec 64} {off : Nat}
    (hoff : offBV.toNat = off) (h58 : off < 2 ^ 58) :
    base + offBV * 8#64 = base + BitVec.ofNat 64 (8 * off) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hoff]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  rw [h8, Nat.mod_eq_of_lt (n_mul8_lt64 h58),
    Nat.mod_eq_of_lt (Nat.mul_comm _ 8 ▸ n_mul8_lt64 h58), Nat.mul_comm]

private theorem scr_ptr2_eq {base aBV bBV : BitVec 64} {a b : Nat}
    (ha : aBV.toNat = a) (hb : bBV.toNat = b) (h58 : a + b < 2 ^ 58) :
    base + aBV * 8#64 + bBV * 8#64 = base + BitVec.ofNat 64 (8 * (a + b)) := by
  have ha58 : a < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h58
  have hb58 : b < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h58
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ha, hb]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  rw [h8, Nat.mul_comm a 8, Nat.mul_comm b 8,
    Nat.mod_eq_of_lt (n_mul8_lt64 ha58), Nat.mod_eq_of_lt (n_mul8_lt64 hb58),
    ← Nat.mul_add, Nat.mod_eq_of_lt (n_mul8_lt64 h58)]

private theorem sep_swap_left (P Q R : Mem 64 → Prop) :
    (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

private theorem lift_ro_from_R {P R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (Q ⋆ Rx) mR) :
    ∃ Rx, (Q ⋆ Rx) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨Rx, hRx⟩ := hro m2 h2
  refine ⟨P ⋆ Rx, ?_⟩
  have h12 : (P ⋆ (Q ⋆ Rx)) (m1.union m2) := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRx⟩
  rwa [sep_swap_left] at h12

private theorem array64_det {a : BitVec 64} : ∀ {ws : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 a ws m1 → array64 a ws m2 → m1 = m2
  | [], _, _, h1, h2 => by
      rw [array64] at h1 h2; rw [emp_iff] at h1 h2; exact h1.trans h2.symm
  | _ :: _, _, _, h1, h2 => by
      rw [array64] at h1 h2
      rcases sep_iff.mp h1 with ⟨c1, r1, rfl, _, hc1, hr1⟩
      rcases sep_iff.mp h2 with ⟨c2, r2, rfl, _, hc2, hr2⟩
      unfold cell64 at hc1 hc2; rw [← hc1, ← hc2, array64_det hr1 hr2]

private theorem norm_ro_split {A R : Mem 64 → Prop} {ptr : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (hm : (A ⋆ R) m) (hro : ∀ mR, R mR → ∃ Rx, (array64 ptr ws ⋆ Rx) mR) :
    ∃ (P : Mem 64 → Prop),
      (A ⋆ (array64 ptr ws ⋆ P)) m ∧
      ∀ (B : Mem 64 → Prop) (m' : Mem 64), (B ⋆ (array64 ptr ws ⋆ P)) m' → (B ⋆ R) m' := by
  rcases sep_iff.mp hm with ⟨mA, mR, rfl, hdisj, hA, hR⟩
  obtain ⟨Rx, hRx⟩ := hro mR hR
  rcases sep_iff.mp hRx with ⟨mW, mX, hmReq, hdisjW, hW, _⟩
  refine ⟨fun m0 => m0 = mX, ?_, ?_⟩
  · have hWX : (array64 ptr ws ⋆ fun m0 => m0 = mX) mR :=
      sep_iff.mpr ⟨mW, mX, hmReq, hdisjW, hW, rfl⟩
    exact sep_iff.mpr ⟨mA, mR, rfl, hdisj, hA, hWX⟩
  · intro B m' hm'
    rcases sep_iff.mp hm' with ⟨mB, m2, rfl, hdisj2, hB, h2⟩
    rcases sep_iff.mp h2 with ⟨mW', mX', rfl, _, hW', rfl⟩
    rw [array64_det hW' hW, hmReq] at hdisj2 ⊢
    exact sep_iff.mpr ⟨mB, mR, rfl, hdisj2, hB, hR⟩

private theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  rw [List.length_take, List.length_drop, hlen]
  exact Nat.min_eq_left
    (Nat.le_sub_of_add_le' (Nat.succ_mul r stride ▸ Nat.mul_le_mul_right stride hr))

private theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

private theorem scr_stack_cons {p stride sp : Nat} {sa : List (BitVec 8)} {sm : List (BitVec 64)}
    (hsp : 0 < sp) :
    decodeL0C1Stack p stride sa sm sp =
      decodeL0C1Node p stride sa sm (sp - 1) :: decodeL0C1Stack p stride sa sm (sp - 1) := by
  cases sp with
  | zero => exact absurd hsp (Nat.lt_irrefl 0)
  | succ k => rfl

private theorem scr_cs_err_hi_bound {nCoeffHi etaN cnJ tauHi ctHi prod errHi : BitVec 64}
    (hcn0 : 0 ≤ f64ValRat cnJ)
    (hctLe : f64ValRat nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hprodLe : f64ValRat cnJ * f64ValRat ctHi ≤ f64ValRat prod)
    (herrLe : f64ValRat prod + f64ValRat etaN ≤ f64ValRat errHi) :
    f64ValRat nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat etaN ≤ f64ValRat errHi := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hctLe hcn0
  grind

private theorem scr_dot_norm_enc {P : UnifiedProb} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {st0 : BwenL0C1StateStruct} {thWs : List (BitVec 64)}
    {jF : Fin P.p} {cnJ tauHi errHi dLo dHi : BitVec 64}
    (hVal : ValidatedL0C1Prob ps pb P) (hPn : ps.n.toNat = P.n)
    (hxJFin : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jF.val * P.n + i.val) 0#64) = true)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hcnJNN : 0 ≤ f64ValRat cnJ) (hcnJNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnJ))
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (herrBd : f64IsFinite errHi = true →
      f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
        f64ValRat errHi)
    (herrFPos : 0 < ps.n.toNat → f64IsFinite errHi = true)
    (hposD : 0 < ps.n.toNat →
      ∀ ca cb nuHi denLo coeffHi etaN,
        0 ≤ f64ValRat ca → 0 ≤ f64ValRat cb →
        normSq (fun i : Fin ps.n.toNat =>
          f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) ≤
          ratSq (f64ValRat ca) →
        normSq (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) ≤
          ratSq (f64ValRat cb) →
        (ps.n.toNat : Rat) * u64 ≤ f64ValRat nuHi →
        f64ValRat denLo ≤ 1 - f64ValRat nuHi → 0 < f64ValRat denLo →
        f64ValRat nuHi / f64ValRat denLo ≤ f64ValRat coeffHi →
        ((ps.n.toNat : Rat) * eta64) / f64ValRat denLo ≤ f64ValRat etaN →
        f64ValRat coeffHi * (f64ValRat ca * f64ValRat cb) + f64ValRat etaN ≤ f64ValRat errHi →
        f64ValRat dLo ≤ dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) ∧
        dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) ≤ f64ValRat dHi) :
    f64ValRat dLo ≤ P.xtVec (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) jF ∧
    P.xtVec (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) jF ≤ f64ValRat dHi := by
  have hn1 := hVal.hn1
  have hpsPos : 0 < ps.n.toNat := hPn.symm ▸ hn1
  have herrF : f64IsFinite errHi = true := herrFPos hpsPos
  rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
      let aV : RVec n' := fun i =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)
      let bV : RVec n' := fun i => f64ValRat (thWs.getD i.val 0#64)
      normSq aV ≤ ratSq (f64ValRat cnJ) ∧ normSq bV ≤ ratSq (f64ValRat tauHi) ∧
      dot aV bV = P.xtVec θ jF := by
    intro n' hnE; subst hnE
    have hxE : (fun i : Fin P.n =>
        f64ValRat (((pb.xWs.drop (jF.val * P.n)).take P.n).getD i.val 0#64)) = P.col jF :=
      funext fun i => by rw [col_take_getD i.isLt, hVal.hxVal i jF (hxJFin i)]; rfl
    dsimp only; rw [hxE]; exact ⟨hcnJNorm, htauNorm, rfl⟩
  obtain ⟨hcaN', hcbN', hdotE⟩ := hfn ps.n.toNat hPn
  have hres := hposD hpsPos cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN
    hcnJNN htau0 hcaN' hcbN' (by rw [hPn]; exact hnu) hden hdenP hcoeff
    (by rw [hPn]; exact heta) (herrBd herrF)
  rwa [hdotE] at hres

/-- Single-cut `j < P.p` scan invariant tracking completed `cj_buf[0..jLim)` entries. -/
private def ScrCjScanInv (P : UnifiedProb) (nd : L0C1Node P.p) (θ : RVec P.n)
    (jLim : Nat) (cjWs : List (BitVec 64)) : Prop :=
  ∀ k : Fin P.p, k.val < jLim → nd.raw k ≠ 1#8 →
    f64IsFinite (cjWs.getD k.val 0#64) = true ∧
    ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z →
      P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cjWs.getD k.val 0#64)

private theorem scrCjScanInv_init (P : UnifiedProb) (nd : L0C1Node P.p) (θ : RVec P.n)
    (cjWs : List (BitVec 64)) : ScrCjScanInv P nd θ 0 cjWs :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

private theorem scrCjScanInv_skip_fixed0 {P : UnifiedProb} {nd : L0C1Node P.p} {θ : RVec P.n}
    {j : Nat} {cjWs : List (BitVec 64)}
    (hj : j < P.p) (hcjL : cjWs.length = P.p) (hf0 : nd.raw ⟨j, hj⟩ = 1#8)
    (hprev : ScrCjScanInv P nd θ j cjWs) :
    ScrCjScanInv P nd θ (j + 1) (cjWs.set j 0#64) := by
  intro k hk hne
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf; exact absurd hf0 hne
  · rw [list_set_getD_eq _ _ _ _ _ (hcjL ▸ hj)]; simp only [hkj, ↓reduceIte]
    exact hprev k (n_lt_succ_ne hk hkj) hne

private theorem scrCjScanInv_step_active {P : UnifiedProb} {nd : L0C1Node P.p} {θ : RVec P.n}
    {j : Nat} {cjWs : List (BitVec 64)} {cj : BitVec 64}
    (hj : j < P.p) (hcjL : cjWs.length = P.p)
    (hprev : ScrCjScanInv P nd θ j cjWs)
    (hcjF : f64IsFinite cj = true)
    (hcjBd : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      P.xtVec θ ⟨j, hj⟩ * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj) :
    ScrCjScanInv P nd θ (j + 1) (cjWs.set j cj) := by
  intro k hk hne
  rw [list_set_getD_eq _ _ _ _ _ (hcjL ▸ hj)]
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
    simp only [↓reduceIte]; exact ⟨hcjF, hcjBd⟩
  · simp only [hkj, ↓reduceIte]; exact hprev k (n_lt_succ_ne hk hkj) hne

/-! ## 2. Compact 5-Cell Header/Tail Split & 12-Cell Scan Split (FrameCalc-Only) -/

private def scrHdrShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign,
      st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK] ⋆
    array64 (stPtr + 208#64) [st.maxDepth, st.nComps, st.nEvents, st.stride] ⋆
    cell64 (stPtr + 256#64) st.tileCnt ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

private abbrev scrHdrCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
  cell64 (stPtr + 240#64) st.poolLen ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  cell64 (stPtr + 264#64) curP ⋆ scrHdrShield stPtr st

fc_unfold scrHdrCells

private theorem l0c1StMem_split_hdr (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = scrHdrCells stPtr st st.cert.err_code st.curPos := by
  unfold BwenL0C1StateMem scrHdrCells scrHdrShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n,
    st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta,
    st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta,
    st.flags, st.cardK]
  let a3 := [st.poolM]
  let a4 := [st.maxDepth, st.nComps, st.nEvents, st.stride]
  let a5 := [st.poolLen]
  let a6 := [st.sp]
  let a7 := [st.tileCnt]
  let a8 := [st.curPos]
  let a9 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 20 ∧ a3.length = 1 ∧ a4.length = 4 ∧
      a5.length = 1 ∧ a6.length = 1 ∧ a7.length = 1 ∧ a8.length = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  rw [array64_one, array64_one, array64_one, array64_one, array64_one, array64_one]
  change (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
    array64 (stPtr + 40#64) a2 ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
    array64 (stPtr + 208#64) a4 ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
    cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
    cell64 (stPtr + 264#64) st.curPos ⋆ array64 (stPtr + 272#64) a9) = _
  sep_perm!

private theorem l0c1StMem_join_hdr (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP : BitVec 64) :
    scrHdrCells stPtr st errC curP =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC }, curPos := curP } :=
  (l0c1StMem_split_hdr stPtr
    { st with cert := { st.cert with err_code := errC }, curPos := curP }).symm

private theorem scr_state_unpack_hdr {stPtr : BitVec 64} {st : BwenL0C1StateStruct}
    {sb : L0C1Bufs} {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ L0C1StateMem stPtr st sb ⋆ R) m) :
    (scrHdrCells stPtr st st.cert.err_code st.curPos ⋆
      Shield (P ⋆
        array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pColNormHi sb.colNormHiWs ⋆
        array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
        array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
        array (t := i8) st.pTileAssign sb.tileAssignBs ⋆ array64 st.pTileTheta sb.tileThetaWs ⋆
        array64 st.pTileF64 sb.tileF64Ws ⋆ array64 st.pTileU64 sb.tileU64Ws ⋆
        array64 st.pTileClG sb.tileClGWs ⋆ array64 st.pTileMpMax sb.tileMpMaxWs ⋆
        array64 st.pTileMpCnt sb.tileMpCntWs ⋆ array64 st.pCjBuf sb.cjWs ⋆
        array64 st.pTmpBeta sb.tmpBetaWs ⋆ R)) m := by
  unfold L0C1StateMem at hm; rw [l0c1StMem_split_hdr] at hm
  unfold Shield; fperm hm

private theorem scr_state_pack_curpos {stPtr curP : BitVec 64} {st : BwenL0C1StateStruct}
    {sb : L0C1Bufs} {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (scrHdrCells stPtr st st.cert.err_code curP ⋆
      Shield (P ⋆
        array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
        array64 st.pWork2n sb.w2nWs ⋆ array64 st.pColNormHi sb.colNormHiWs ⋆
        array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
        array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
        array (t := i8) st.pTileAssign sb.tileAssignBs ⋆ array64 st.pTileTheta sb.tileThetaWs ⋆
        array64 st.pTileF64 sb.tileF64Ws ⋆ array64 st.pTileU64 sb.tileU64Ws ⋆
        array64 st.pTileClG sb.tileClGWs ⋆ array64 st.pTileMpMax sb.tileMpMaxWs ⋆
        array64 st.pTileMpCnt sb.tileMpCntWs ⋆ array64 st.pCjBuf sb.cjWs ⋆
        array64 st.pTmpBeta sb.tmpBetaWs ⋆ R)) m) :
    (P ⋆ L0C1StateMem stPtr { st with curPos := curP } sb ⋆ R) m := by
  unfold L0C1StateMem
  rw [show BwenL0C1StateMem stPtr { st with curPos := curP } =
      scrHdrCells stPtr st st.cert.err_code curP from
    (l0c1StMem_join_hdr stPtr st st.cert.err_code curP).symm]
  unfold Shield at hm; fperm hm

private def scrScanShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n] ⋆
    array64 (stPtr + 104#64) [st.pStackMm, st.pTileAssign, st.pTileTheta] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt] ⋆
    array64 (stPtr + 176#64) [st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth,
      st.nComps, st.nEvents] ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    array64 (stPtr + 256#64) [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin] ⋆
    cell64 (stPtr + 304#64) st.minDLo)

private abbrev scrScanCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
  cell64 (stPtr + 296#64) st.etaN ⋆ scrScanShield stPtr st

private def scrScanNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
  cell64 (stPtr + 296#64) st.etaN ⋆ scrScanShield stPtr st

fc_unfold scrScanCells

private theorem scrScanCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    scrScanCells stPtr st errC tlo thi =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ scrScanNoTmp stPtr st errC) := by
  unfold scrScanCells scrScanNoTmp; sep_perm!

private theorem l0c1StMem_split_scan (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      scrScanCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi := by
  unfold BwenL0C1StateMem scrScanCells scrScanShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n]
  let a3 := [st.pColNormHi, st.pColNormOk, st.pStackAssign]
  let a4 := [st.pStackMm, st.pTileAssign, st.pTileTheta]
  let a5 := [st.pTileF64]
  let a6 := [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt]
  let a7 := [st.pCjBuf]
  let a8 := [st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents]
  let a9 := [st.stride]
  let a10 := [st.poolLen]
  let a11 := [st.sp]
  let a12 := [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin]
  let a13 := [st.nCoeffHi, st.etaN]
  let a14 := [st.minDLo]
  let pL := a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7
  let pR := a8 ++ a9 ++ a10 ++ a11 ++ a12 ++ a13 ++ a14
  have hpL : pL.length = 22 := rfl
  change array64 stPtr (pL ++ pR) = _
  rw [array64_append, hpL]
  have hLeft : array64 stPtr pL =
      (array64 stPtr a0 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
        cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
        array64 (stPtr + 56#64) a2 ⋆ cell64 (stPtr + 80#64) st.pColNormHi ⋆
        cell64 (stPtr + 88#64) st.pColNormOk ⋆ cell64 (stPtr + 96#64) st.pStackAssign ⋆
        array64 (stPtr + 104#64) a4 ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
        array64 (stPtr + 136#64) a6 ⋆ cell64 (stPtr + 168#64) st.pCjBuf) := by
    dsimp only [pL]; repeat rw [array64_append]
    have hl : a0.length = 4 ∧ a1.length = 3 ∧ a2.length = 3 ∧ a3.length = 3 ∧ a4.length = 3 ∧
        a5.length = 1 ∧ a6.length = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hl]
    have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 =
        (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
          cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
      change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
        (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
          (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆ emp))) = _
      rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl, sep_assoc]
    have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 3))) a3 =
        (cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
          cell64 (stPtr + 96#64) st.pStackAssign) := by
      change (cell64 (stPtr + 80#64) st.pColNormHi ⋆
        (cell64 (stPtr + 80#64 + 8#64) st.pColNormOk ⋆
          (cell64 (stPtr + 80#64 + 8#64 + 8#64) st.pStackAssign ⋆ emp))) = _
      rw [sep_emp, show stPtr + 80#64 + 8#64 = stPtr + 88#64 by rw [BitVec.add_assoc]; rfl,
        show stPtr + 88#64 + 8#64 = stPtr + 96#64 by rw [BitVec.add_assoc]; rfl, sep_assoc]
    rw [hc1, hc3, array64_one, array64_one]
    change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 56#64) a2 ⋆ _ ⋆ array64 (stPtr + 104#64) a4 ⋆
      cell64 (stPtr + 128#64) st.pTileF64 ⋆ array64 (stPtr + 136#64) a6 ⋆
      cell64 (stPtr + 168#64) st.pCjBuf) = _
    sep_perm!
  have hRight : array64 (stPtr + BitVec.ofNat 64 (8 * 22)) pR =
      (array64 (stPtr + 176#64) a8 ⋆ cell64 (stPtr + 232#64) st.stride ⋆
        cell64 (stPtr + 240#64) st.poolLen ⋆ cell64 (stPtr + 248#64) st.sp ⋆
        array64 (stPtr + 256#64) a12 ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
        cell64 (stPtr + 296#64) st.etaN ⋆ cell64 (stPtr + 304#64) st.minDLo) := by
    dsimp only [pR]; repeat rw [array64_append]
    have hr : a8.length = 7 ∧ a9.length = 1 ∧ a10.length = 1 ∧ a11.length = 1 ∧
        a12.length = 4 ∧ a13.length = 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [List.length_append, hr]
    rw [show stPtr + BitVec.ofNat 64 (8 * 22) = stPtr + 176#64 from rfl,
      array64_one, array64_one, array64_one, array64_one]
    have hc13 : array64 (stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1 + 4))) a13 =
        (cell64 (stPtr + 288#64) st.nCoeffHi ⋆ cell64 (stPtr + 296#64) st.etaN) := by
      rw [show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1 + 4)) = stPtr + 288#64 by
        rw [BitVec.add_assoc]; rfl]
      change (cell64 (stPtr + 288#64) st.nCoeffHi ⋆
        (cell64 (stPtr + 288#64 + 8#64) st.etaN ⋆ emp)) = _
      rw [sep_emp, show stPtr + 288#64 + 8#64 = stPtr + 296#64 by rw [BitVec.add_assoc]; rfl]
    rw [hc13,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * 7) = stPtr + 232#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1)) = stPtr + 240#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1)) = stPtr + 248#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1)) = stPtr + 256#64 by
        rw [BitVec.add_assoc]; rfl,
      show stPtr + 176#64 + BitVec.ofNat 64 (8 * (7 + 1 + 1 + 1 + 4 + 2)) = stPtr + 304#64 by
        rw [BitVec.add_assoc]; rfl]; sep_perm!
  rw [hLeft, hRight]; sep_perm!

private theorem l0c1StMem_join_scan (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    scrScanCells stPtr st errC tlo thi =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_scan stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

private theorem scr_pack_prob {probPtr : BitVec 64} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {m0 : Mem 64} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)) m0 ↔
    L0C1ProbMem probPtr ps pb m0 := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords Shield; sep_perm!

private abbrev scrScanMem (probPtr stPtr topPtr errC tlo thi : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (st0 : BwenL0C1StateStruct)
    (cnHi tf cj : List (BitVec 64)) (cnOk topRow : List (BitVec 8))
    (RprobRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest ⋆
    scrScanCells stPtr st0 errC tlo thi ⋆
    array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
    array (t := i8) topPtr topRow ⋆
    array64 st0.pTileF64 tf ⋆ array64 st0.pCjBuf cj ⋆ RsbSh ⋆ R

private theorem scr_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs}
    {cnHi tf cj : List (BitVec 64)} {cnOk : List (BitVec 8)}
    (hsbWf : L0C1BufsWf n p M maxD sb0)
    (h1 : cnHi.length = p) (h2 : cnOk.length = bwenAlign8 p)
    (h3 : tf.length = 128) (h4 : cj.length = p) :
    L0C1BufsWf n p M maxD
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf, cjWs := cj } :=
  ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, h1, h2, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, h3, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h4, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem scr_pack_all {probPtr stPtr errC tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi tf cj : List (BitVec 64)} {cnOk : List (BitVec 8)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hSaSplit : array (t := i8) st0.pStackAssign sb0.stackAssignBs =
      (array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
        ((sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)) ⋆
        (array (t := i8) st0.pStackAssign
          (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
         array (t := i8) (st0.pStackAssign +
            BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
          (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p)))))
    (hm' : scrScanMem probPtr stPtr (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) errC tlo thi
      ps pb st0 cnHi tf cj cnOk
      ((sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p))
      (Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs))
      (Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆
        (array (t := i8) st0.pStackAssign
          (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
         array (t := i8) (st0.pStackAssign +
            BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
          (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))) ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
        array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
        array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs))
      R m') :
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf, cjWs := cj } ⋆
      R) m' := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
  rw [← l0c1StMem_join_scan stPtr st0 errC tlo thi, hSaSplit]
  dsimp only [scrScanMem] at hm'; unfold Shield at hm'
  fperm hm'

/-! ## 3. Factored Sub-Expressions (`c0_subexpr!`) -/

private c0_subexpr! scrAfterGuardsSub from l0c1_screen_top_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF]

private c0_subexpr! scrScanSub from scrAfterGuardsSub at [to_group 1, entry, to_jnz 1, jnzF]

private c0_subexpr! scrJLoopSub from scrScanSub at [to_loop 1]

private c0_subexpr! scrJActiveSub from scrJLoopSub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, to_group 1]

private c0_subexpr! scrTailSub from scrAfterGuardsSub at [to_group 1, body 0]

private c0_subexpr! scrApplyFinishSub from scrTailSub at [to_jnz 1, jnzT]

/-! ## 4. Active-Coordinate Step (`col_norm_ok` Cache + `iv_dot_norm_f64` + `coord_conj_hi`) -/

private theorem scr_j_active_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr stPtr topPtr thPtr ctHi tauHi jBV tloJ thiJ : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {thWs cnHiJ tfJ cjJ : List (BitVec 64)}
    {cnOkJ topRow : List (BitVec 8)}
    {RprobRest RsbSh R : Mem 64 → Prop} {mJ : Mem 64} {Jnext : Cont []}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCnJ : ColNormCacheOk P pb cnHiJ cnOkJ)
    (hjLt : jBV.toNat < P.p) (hPn : ps.n.toNat = P.n)
    (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hthL : thWs.length = P.n)
    (hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR)
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hctLe : f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hcnHiJL : cnHiJ.length = P.p) (hcnOkJL : cnOkJ.length = bwenAlign8 P.p)
    (htfJL : tfJ.length = 128) (hcjJL : cjJ.length = P.p)
    (hmJ : scrScanMem probPtr stPtr topPtr st0.cert.err_code tloJ thiJ ps pb st0
      cnHiJ tfJ cjJ cnOkJ topRow RprobRest RsbSh R mJ)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi tf cj : List (BitVec 64)) (cnOk : List (BitVec 8))
      (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 → cj.length = P.p →
      scrScanMem probPtr stPtr topPtr errC tlo thi ps pb st0 cnHi tf cj cnOk topRow
        RprobRest RsbSh R m' →
      Q (false, ()) m')
    (hAfter : ∀ (tlo' thi' cj : BitVec 64) (cnHi' : List (BitVec 64))
      (cnOk' : List (BitVec 8)) (m' : Mem 64),
      scrScanMem probPtr stPtr topPtr st0.cert.err_code tlo' thi' ps pb st0
        cnHi' tfJ (cjJ.set jBV.toNat cj) cnOk' topRow RprobRest RsbSh R m' →
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p →
      ColNormCacheOk P pb cnHi' cnOk' →
      f64IsFinite cj = true →
      (∀ z : Rat, loSat (P.lo ⟨jBV.toNat, hjLt⟩) z → hiSat (P.hi ⟨jBV.toNat, hjLt⟩) z →
        P.xtVec (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ⟨jBV.toNat, hjLt⟩ * z ≤
          P.penCoord ⟨jBV.toNat, hjLt⟩ z + f64ValRat cj) →
      Jnext () m') :
    wp Γ Q X (scrJActiveSub probPtr stPtr ps.n thPtr ctHi jBV (Jnext, ())
      (ps.pX + jBV * ps.n * 8#64)) mJ := by
  unfold scrJActiveSub
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hn1 := hVal.hn1
  have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
  refine wp_join_group_eb (ts := [])
    (fun () m1 =>
      ∃ (tlo1 thi1 : BitVec 64) (cnHi1 : List (BitVec 64)) (cnOk1 : List (BitVec 8)),
        scrScanMem probPtr stPtr topPtr st0.cert.err_code tlo1 thi1 ps pb st0
          cnHi1 tfJ cjJ cnOk1 topRow RprobRest RsbSh R m1 ∧
        cnHi1.length = P.p ∧ cnOk1.length = bwenAlign8 P.p ∧
        ColNormCacheOk P pb cnHi1 cnOk1 ∧ cnOk1.getD jBV.toNat 0#8 ≠ 0#8)
    (fun Jcn hJcn => ?_)
    (fun _ () m1 ⟨tlo1, thi1, cnHi1, cnOk1, hm1, hcnHiL, hcnOkL, hCn1, hOkJ⟩ => ?_)
  · -- Lazy `col_norm_ok[j]` check
    sym =>
      fsteps_nogrp
      · -- `col_norm_ok[j] == 0`: compute `iv_norm2_sq_f64` + `f64_sqrt_hi`
        ftactic =>
          let Rnorm : Mem 64 → Prop :=
            array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆
            (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
             array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
               (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ array64 ps.pY pb.yWs ⋆ RprobRest ⋆
            scrScanNoTmp stPtr st0 st0.cert.err_code ⋆
            array64 st0.pColNormHi cnHiJ ⋆ array (t := i8) st0.pColNormOk cnOkJ ⋆
            array (t := i8) topPtr topRow ⋆
            array64 st0.pTileF64 tfJ ⋆ array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
          have hmNormPre : (cell64 (stPtr + 40#64) tloJ ⋆ cell64 (stPtr + 48#64) thiJ ⋆
              array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ Rnorm) mJ := by
            rw [hXColSplit] at hmJ
            dsimp only [xCol, Rnorm, scrScanNoTmp]; fperm hmJ
          refine head_wp_call
            (vs := (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
            (hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) mJ _ X
              ⟨xCol, tloJ, thiJ, Rnorm, hmNormPre,
                hxColL.trans hPn.symm, Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl),
                fun okN nLo nHi mN hmN hokN => ?_⟩)
          have hmN' : scrScanMem probPtr stPtr topPtr st0.cert.err_code nLo nHi ps pb st0
              cnHiJ tfJ cjJ cnOkJ topRow RprobRest RsbSh R mN := by
            dsimp only [scrScanMem, Rnorm, xCol] at hmN ⊢
            rw [hXColSplit, scrScanCells_split_tmp]; fperm hmN
          clear hmN hmNormPre
          cases okN
          · sym => fsteps; tactic =>
              exact hErrRet 1#64 nLo nHi cnHiJ tfJ cjJ cnOkJ _ hcnHiJL hcnOkJL htfJL hcjJL
                (by fperm)
          obtain ⟨_, _, _, hxColFin, _, hNormGe⟩ := hokN rfl
          sym =>
            fsteps_nogrp
            fcall hSqrtHi; rename_i cnHi hCnHi
            fsteps_nogrp
            · tactic =>
                have hcnF : f64IsFinite cnHi = true :=
                  (f64IsFinite_iff_expMask cnHi).mpr (by assumption)
                obtain ⟨_, _, hcnNN, hcnSq⟩ := hCnHi hcnF
                have hxAllFin : ∀ i : Fin P.n,
                    f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true := by
                  intro i; have h := hxColFin ⟨i.val, hPn.symm ▸ i.isLt⟩
                  dsimp only [xCol] at h; rw [col_take_getD i.isLt] at h; exact h
                have hColNorm : normSq (P.col jF) ≤ ratSq (f64ValRat cnHi) := by
                  have hEq : normSq (fun i : Fin ps.n.toNat =>
                      f64ValRat (xCol.getD i.val 0#64)) = normSq (P.col jF) := by
                    unfold normSq UnifiedProb.col
                    have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                        finSum (fun i : Fin n' => ratSq (f64ValRat (xCol.getD i.val 0#64))) =
                        finSum (fun i : Fin P.n => ratSq (P.X i jF)) := by
                      intro n' hnE; subst hnE
                      refine finSum_congr fun i => ?_
                      dsimp only [xCol]; rw [col_take_getD i.isLt, hVal.hxVal i jF (hxAllFin i)]
                    exact hfn ps.n.toNat hPn
                  rw [hEq] at hNormGe; exact Rat.le_trans hNormGe hcnSq
                have hjOk : jBV.toNat < cnOkJ.length :=
                  hcnOkJL ▸ Nat.lt_of_lt_of_le hjLt hStrGeP
                refine ⟨nLo, nHi, cnHiJ.set jBV.toNat cnHi, cnOkJ.set jBV.toNat 1#8,
                  by subst_vars; fperm!, by simp [hcnHiJL], by simp [hcnOkJL], ?_, ?_⟩
                · intro k hok
                  rw [list_set_getD_eq _ _ _ _ _ hjOk] at hok
                  rw [list_set_getD_eq _ _ _ _ _ (hcnHiJL ▸ hjLt)]
                  by_cases hkj : k.val = jBV.toNat
                  · have hkf : k = jF := Fin.ext hkj; subst hkf
                    simp only [jF, ↓reduceIte]; exact ⟨hcnF, hcnNN, hxAllFin, hColNorm⟩
                  · simp only [hkj, ↓reduceIte] at hok ⊢; exact hCnJ k hok
                · rw [list_set_getD_eq _ _ _ _ _ hjOk]; simp only [↓reduceIte]; decide
            · tactic =>
                exact hErrRet 1#64 nLo nHi cnHiJ tfJ cjJ cnOkJ _ hcnHiJL hcnOkJL htfJL hcjJL
                  (by fperm)
      · -- `col_norm_ok[j] != 0`: already cached
        tactic =>
          have hne : cnOkJ.getD jBV.toNat 0#8 ≠ 0#8 := by
            rw [← getElem_eq_getD cnOkJ 0#8 (hcnOkJL ▸ Nat.lt_of_lt_of_le hjLt hStrGeP) rfl]
            exact bv8_ne_of_setWidth32_ne (by assumption)
          exact ⟨tloJ, thiJ, cnHiJ, cnOkJ, hmJ, hcnHiJL, hcnOkJL, hCnJ, hne⟩
  · -- After `col_norm_ok` join: compute `err_hi`, `iv_dot_norm_f64`, `l0c1_coord_conj_hi`
    obtain ⟨_, hcnJNN, hxJFin, hcnJNorm⟩ := hCn1 jF hOkJ
    let cnJ := cnHi1.getD jBV.toNat 0#64
    sym =>
      fsteps_nogrp
      fcall hMulHi; rename_i prodErr hProdErr
      fsteps_nogrp
      fcall hAddHi; rename_i errHi hErrHi
      fsteps_nogrp
      ftactic =>
        have hcnEq : cnHi1[jBV.toNat]'(hcnHiL ▸ hjLt) = cnJ :=
          getElem_eq_getD cnHi1 0#64 (hcnHiL ▸ hjLt) rfl
        have herrBd : f64IsFinite errHi = true →
            f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) + f64ValRat st0.etaN ≤
              f64ValRat errHi := by
          intro herrF
          obtain ⟨hprodF, _, haddLe⟩ := hErrHi herrF
          obtain ⟨_, _, hmulLe⟩ := hProdErr hprodF
          rw [hcnEq] at hmulLe
          exact scr_cs_err_hi_bound hcnJNN hctLe hmulLe haddLe
        let RdotN : Mem 64 → Prop :=
          array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest ⋆
          scrScanNoTmp stPtr st0 st0.cert.err_code ⋆
          array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
          array (t := i8) topPtr topRow ⋆
          array64 st0.pTileF64 tfJ ⋆ array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
        refine head_wp_call
          (vs := (ps.pX + jBV * ps.n * 8#64, thPtr, ps.n, errHi, stPtr + 40#64, stPtr + 48#64,
            ())) rfl
          (hDotNorm (ps.pX + jBV * ps.n * 8#64, thPtr, ps.n, errHi, stPtr + 40#64,
            stPtr + 48#64, ()) m1 _ X
            ⟨xCol, thWs, tlo1, thi1, RdotN,
              by dsimp only [RdotN, scrScanNoTmp]; fperm hm1,
              fun mR hmR => ⟨by
                dsimp only [RdotN] at hmR; rw [hXColSplit] at hmR; dsimp only [xCol]
                exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                  ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                  (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                   array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                     (pb.xWs.drop (jBV.toNat * P.n + P.n))) ⋆ array64 ps.pY pb.yWs ⋆ RprobRest ⋆
                  scrScanNoTmp stPtr st0 st0.cert.err_code ⋆
                  array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                  array (t := i8) topPtr topRow ⋆
                  array64 st0.pTileF64 tfJ ⋆ array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R, fperm% hmR⟩,
                lift_ro_from_R (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆
                    array64 ps.pY pb.yWs ⋆ RprobRest ⋆ scrScanNoTmp stPtr st0 st0.cert.err_code ⋆
                    array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
                    array (t := i8) topPtr topRow ⋆ array64 st0.pTileF64 tfJ ⋆
                    array64 st0.pCjBuf cjJ ⋆ RsbSh)
                  (by dsimp only [RdotN] at hmR; fperm hmR) hThRo⟩,
              hxColL.trans hPn.symm, hthL.trans hPn.symm,
              Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl),
              fun okD dLo dHi mD hmD hokD => ?_⟩)
        have hmD' : scrScanMem probPtr stPtr topPtr st0.cert.err_code dLo dHi ps pb st0
            cnHi1 tfJ cjJ cnOk1 topRow RprobRest RsbSh R mD := by
          dsimp only [scrScanMem, RdotN] at hmD ⊢; rw [scrScanCells_split_tmp]; fperm hmD
        clear hmD
        cases okD
        · sym => fsteps; tactic =>
            exact hErrRet 5#64 dLo dHi cnHi1 tfJ cjJ cnOk1 _ hcnHiL hcnOkL htfJL hcjJL (by fperm)
        obtain ⟨_, _, _, _, hposD, herrFPos⟩ := hokD rfl
        have hEnc := scr_dot_norm_enc hVal hPn hxJFin hCs hcnJNN hcnJNorm htau0 htauNorm
          herrBd herrFPos hposD
        let Rconj : Mem 64 → Prop :=
          Shield (scrScanCells stPtr st0 st0.cert.err_code dLo dHi) ⋆
          array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
          array (t := i8) topPtr topRow ⋆
          array64 st0.pTileF64 tfJ ⋆ array64 st0.pCjBuf cjJ ⋆ RsbSh ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call (vs := (probPtr, jBV, dLo, dHi, ())) rfl
              (hConj (probPtr, jBV, dLo, dHi, ()) mD _ X
                ⟨ps, pb, P, Rconj, hjLt,
                  by
                    have h1 : ((array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest) ⋆ Rconj) mD := by
                      dsimp only [Rconj, scrScanMem] at hmD' ⊢; unfold Shield; fperm hmD'
                    obtain ⟨m1', m2', rfl, hsp, hm1', hm2'⟩ := sep_iff.mp h1
                    exact sep_iff.mpr ⟨m1', m2', rfl, hsp, (hPackProb m1').mp hm1', hm2'⟩,
                  hVal, fun cj hCjPost => ?_⟩)
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hcjF : f64IsFinite cj = true :=
                    (f64IsFinite_iff_expMask cj).mpr (by assumption)
                  obtain ⟨_, _, hCjBd⟩ := hCjPost hcjF
                  exact hAfter dLo dHi cj cnHi1 cnOk1 _ (by fperm!) hcnHiL hcnOkL hCn1 hcjF
                    (fun z hlo hhi => hCjBd _ z hEnc.1 hEnc.2 hlo hhi)
              · tactic =>
                  exact hErrRet 4#64 dLo dHi cnHi1 tfJ cjJ cnOk1 _ hcnHiL hcnOkL htfJL hcjJL
                    (by fperm)

/-! ## 5. Single-Cut `while (j < p)` Loop WP -/

private theorem scr_j_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr stPtr topPtr thPtr dualFit ctHi tauHi tlo0 thi0 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {thWs : List (BitVec 64)}
    {topRow : List (BitVec 8)} {RprobRest RsbSh R : Mem 64 → Prop}
    {m0 : Mem 64} {Js : Cont []}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p)
    (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hthL : thWs.length = P.n)
    (hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR)
    (htopL : topRow.length = bwenAlign8 P.p)
    (hTopGetD : ∀ k : Fin P.p, topRow.getD k.val 0#8 =
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)).raw k)
    (htau0 : 0 ≤ f64ValRat tauHi)
    (htauNorm : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤
      ratSq (f64ValRat tauHi))
    (hctLe : f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hm0 : scrScanMem probPtr stPtr topPtr st0.cert.err_code tlo0 thi0 ps pb st0
      sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs sb0.colNormOkBs topRow RprobRest RsbSh R m0)
    (hPackProb : ∀ m0,
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest) m0 ↔
      L0C1ProbMem probPtr ps pb m0)
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi tf cj : List (BitVec 64)) (cnOk : List (BitVec 8))
      (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 → cj.length = P.p →
      scrScanMem probPtr stPtr topPtr errC tlo thi ps pb st0 cnHi tf cj cnOk topRow
        RprobRest RsbSh R m' →
      Q (false, ()) m')
    (hDone : ∀ (tlo' thi' : BitVec 64) (cnHi' cj' : List (BitVec 64)) (cnOk' : List (BitVec 8))
      (m' : Mem 64),
      scrScanMem probPtr stPtr topPtr st0.cert.err_code tlo' thi' ps pb st0
        cnHi' (sb0.tileF64Ws.set 0 dualFit) cj' cnOk' topRow RprobRest RsbSh R m' →
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p → cj'.length = P.p →
      ColNormCacheOk P pb cnHi' cnOk' →
      ScrCjScanInv P
        (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) P.p cj' →
      Js () m') :
    wp Γ Q X (scrJLoopSub probPtr stPtr ps.n ps.p (Js, ()) thPtr topPtr dualFit ctHi) m0 := by
  unfold scrJLoopSub
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  have htfL : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mJ =>
      ∃ (tloJ thiJ : BitVec 64) (cnHiJ cjJ : List (BitVec 64)) (cnOkJ : List (BitVec 8)),
        scrScanMem probPtr stPtr topPtr st0.cert.err_code tloJ thiJ ps pb st0
          cnHiJ sb0.tileF64Ws cjJ cnOkJ topRow RprobRest RsbSh R mJ ∧
        cnHiJ.length = P.p ∧ cnOkJ.length = bwenAlign8 P.p ∧ cjJ.length = P.p ∧
        jBV.toNat ≤ P.p ∧ ColNormCacheOk P pb cnHiJ cnOkJ ∧
        ScrCjScanInv P ndTop θ jBV.toNat cjJ)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J0 hJ0 => by
      sym => fsteps; tactic =>
        exact ⟨tlo0, thi0, sb0.colNormHiWs, sb0.cjWs, sb0.colNormOkBs, hm0,
          hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          Nat.zero_le _, hCn0, scrCjScanInv_init P ndTop θ sb0.cjWs⟩)
    (fun J0 (jBV, ()) mJ ⟨tloJ, thiJ, cnHiJ, cjJ, cnOkJ, hmJ, hcnHiJL, hcnOkJL, hcjJL,
      hjLe, hCnJ, hScanJ⟩ ihJ => ?_)
  by_cases hjDone : P.p ≤ jBV.toNat
  · -- Exit `while (j < p)` (`j == p`): store `st->tile_f64[0] = dual_fit`, jump to `Js`!
    have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe hjDone
    sym => fsteps; tactic =>
      exact hDone tloJ thiJ cnHiJ cjJ cnOkJ _ (by fperm!) hcnHiJL hcnOkJL hcjJL hCnJ
        (fun k hk hne => hScanJ k (hjEq.symm ▸ hk) hne)
  · -- Body of `while (j < p)` (`j < p`)
    have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_toNat jBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hjLt hpM)) (d_true rfl))
    sym =>
      fsteps_nogrp
      fstep
      ftactic =>
        have hJnext : ∀ (tlo' thi' : BitVec 64) (cnHi' cj' : List (BitVec 64))
            (cnOk' : List (BitVec 8)) (m' : Mem 64),
            scrScanMem probPtr stPtr topPtr st0.cert.err_code tlo' thi' ps pb st0
              cnHi' sb0.tileF64Ws cj' cnOk' topRow RprobRest RsbSh R m' →
            cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p → cj'.length = P.p →
            ColNormCacheOk P pb cnHi' cnOk' →
            ScrCjScanInv P ndTop θ (jBV.toNat + 1) cj' →
            J () m' := by
          intro tlo' thi' cnHi' cj' cnOk' m' hm' h1 h2 h3 hCn hSc
          apply hJ () m'
          sym =>
            fsteps_nogrp
            · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
            · tactic =>
                exact ⟨tlo', thi', cnHi', cj', cnOk', hm', h1, h2, h3,
                  hj1 ▸ hjLt, hCn, by rw [hj1]; exact hSc⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · -- `top[j] == L0C1_FIXED0`: store `cj_buf[j] = 0.0`, skip!
            tactic =>
              have hf0 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 1#8 := by
                rw [← hTopGetD ⟨jBV.toNat, hjLt⟩,
                  ← getElem_eq_getD topRow 0#8 (htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGeP) rfl]
                exact bv8_eq_of_setWidth32_eq (b := 1#8) (by assumption)
              exact hJnext tloJ thiJ cnHiJ (cjJ.set jBV.toNat 0#64) cnOkJ _
                (by fperm!) hcnHiJL hcnOkJL (by simp [hcjJL]) hCnJ
                (scrCjScanInv_skip_fixed0 hjLt hcjJL hf0 hScanJ)
          · -- `top[j] != L0C1_FIXED0`: delegate to `scr_j_active_wp`!
            ftactic =>
              fsplit_wp (scr_j_active_wp hAddHi hMulHi hSqrtHi hNorm hDotNorm hConj
                hVal hCs hCnJ hjLt hPn hnM hpM hStrGeP hthL hThRo htau0 htauNorm hctLe
                hcnHiJL hcnOkJL htfL hcjJL hmJ hPackProb hErrRet
                (fun tlo' thi' cj cnHi' cnOk' m' hm' h1 h2 hCn hcjF hcjBd =>
                  hJnext tlo' thi' cnHi' (cjJ.set jBV.toNat cj) cnOk' m' hm'
                    h1 h2 (List.length_set.trans hcjJL) hCn
                    (scrCjScanInv_step_active hjLt hcjJL hScanJ hcjF hcjBd)))

/-! ## 6. Single-Cut `!is_rescr` Scan Branch (`iv_dot` + `iv_norm2_sq` + `j`-Loop) -/

private theorem scr_scan_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr nFix pos1 : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    {m0 : Mem 64} {Js : Cont []}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2) (htc0 : st0.tileCnt = 0#64)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hclen58 : certWs.length < 2 ^ 58)
    (hThFit : pos1.toNat + nFix.toNat + P.n ≤ certWs.length)
    (hm0 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m0)
    (hErrFail : ∀ (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      Q (false, ()) m')
    (hJoin : ∀ (st1 : BwenL0C1StateStruct) (sb1 : L0C1Bufs) (m1 : Mem 64),
      L0C1PtEq st1 st0 →
      st1.poolLen = st0.poolLen → st1.sp = st0.sp → st1.tileCnt = 0#64 →
      st1.curPos = st0.curPos → st1.leavesChecked = st0.leavesChecked →
      st1.minDLo = st0.minDLo →
      sb1.poolPHiWs = sb0.poolPHiWs → sb1.poolBetaWs = sb0.poolBetaWs →
      sb1.stackAssignBs = sb0.stackAssignBs → sb1.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1 →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sb1 ⋆ R) m1 →
      ColNormCacheOk P pb sb1.colNormHiWs sb1.colNormOkBs →
      CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (sb1.tileF64Ws.getD 0 0#64) sb1.cjWs →
      Js () m1) :
    wp Γ Q X (scrScanSub probPtr certWPtr stPtr ps.n ps.p nFix pos1 (Js, ())) m0 := by
  unfold scrScanSub
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hnLt58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl)
  have hStrGeP : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : st0.maxDepth.toNat ≤ 16386 := Nat.le_trans hmdLe (Nat.add_le_add_right hpM 2)
    have h2 : bwenAlign8 P.p ≤ 16392 := by
      unfold bwenAlign8
      exact Nat.le_trans
        (Nat.mul_le_mul_right 8 (Nat.div_le_div_right (c := 8) (Nat.add_le_add_right hpM 7)))
        (d_true rfl)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (d_true rfl)
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le
      (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ _ from hspPos))]; rfl
  have hspSubLt : (st0.sp - 1#64).toNat < st0.maxDepth.toNat :=
    hspm1 ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hspPos (d_true rfl)) hspLe
  have hSaSplit := array_i8_row_split (base := st0.pStackAssign) (bs := sb0.stackAssignBs)
    (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hsbWf.2.2.2.2.2.1 hspSubLt hStrEq hProdStack
  let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topRow := (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p)).take
    (bwenAlign8 P.p)
  have htopL : topRow.length = bwenAlign8 P.p := i8_row_take_len hsbWf.2.2.2.2.2.1 hspSubLt
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  have hTopGetD : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k := by
    intro k; dsimp only [topRow, ndTop, decodeL0C1Node]
    rw [i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGeP), hspm1, hStrEq]
  let thPtr := certWPtr + pos1 * 8#64 + nFix * 8#64
  let thWs := (certWs.drop (pos1.toNat + nFix.toNat)).take P.n
  have hthL : thWs.length = P.n := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hThFit)
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  have hThPtrEq : thPtr = certWPtr + BitVec.ofNat 64 (8 * (pos1.toNat + nFix.toNat)) :=
    scr_ptr2_eq rfl rfl (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hThFit) hclen58)
  have hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR := by
    intro mR hmR; obtain ⟨Rw, hRw⟩ := (hRo mR hmR).2.2
    rw [hThPtrEq]; exact array64_slice_ro hRw hThFit
  let RprobRest : Mem 64 → Prop :=
    Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆
      (array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p)) ⋆
       array (t := i8) (st0.pStackAssign +
          BitVec.ofNat 64 ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p))) ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPackProb : ∀ m',
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobRest) m' ↔
      L0C1ProbMem probPtr ps pb m' := fun _ => scr_pack_prob
  have hPtSelf := l0c1PtEq_refl st0
  have hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi tf cj : List (BitVec 64))
      (cnOk : List (BitVec 8)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 → cj.length = P.p →
      scrScanMem probPtr stPtr topPtr errC tlo thi ps pb st0 cnHi tf cj cnOk topRow
        RprobRest RsbSh R m' →
      Q (false, ()) m' := by
    intro errC tlo thi cnHi tf cj cnOk m' h1 h2 h3 h4 hm'
    exact hErrFail
      { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
      { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, tileF64Ws := tf, cjWs := cj }
      m' hPtSelf rfl rfl htc0 rfl rfl rfl rfl
      (scr_mk_wf hsbWf h1 h2 h3 h4) (scr_pack_all (P := P) hSaSplit hm')
  have hmU : scrScanMem probPtr stPtr topPtr st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi
      ps pb st0 sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs sb0.colNormOkBs topRow
      RprobRest RsbSh R m0 := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm0
    rw [l0c1StMem_split_scan, hSaSplit] at hm0
    dsimp only [scrScanMem, topPtr, topRow, RprobRest, RsbSh]; unfold Shield
    fperm hm0
  clear hm0
  let Rmid : Mem 64 → Prop :=
    Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      scrScanNoTmp stPtr st0 st0.cert.err_code ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) topPtr topRow ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh)
  let Rdot : Mem 64 → Prop := array64 ps.pY pb.yWs ⋆ Rmid ⋆ R
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (ps.pY, thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
        (hDot (ps.pY, thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m0 _ X
          ⟨pb.yWs, thWs, st0.cert.tmp_lo, st0.cert.tmp_hi, Rdot,
            by dsimp only [Rdot, Rmid, scrScanNoTmp]; unfold Shield; fperm hmU,
            fun mR hmR => ⟨⟨Rmid ⋆ R, by dsimp only [Rdot] at hmR; fperm hmR⟩,
              lift_ro_from_R (P := array64 ps.pY pb.yWs ⋆ Rmid)
                (by dsimp only [Rdot] at hmR; fperm hmR) hThRo⟩,
            by rw [hVal.hyL, hPn], hthL.trans hPn.symm, hnLt58,
            fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩)
      cases ok1
      · have hm1' : scrScanMem probPtr stPtr topPtr st0.cert.err_code ytLo ytHi ps pb st0
            sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs sb0.colNormOkBs topRow RprobRest RsbSh R m1 := by
          dsimp only [scrScanMem, Rdot, Rmid] at hm1 ⊢; unfold Shield at hm1
          rw [scrScanCells_split_tmp]; fperm hm1
        clear hm1
        sym => fsteps; tactic =>
          exact hErrRet 5#64 ytLo ytHi sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs sb0.colNormOkBs _
            hsbWf.2.2.2.1 hsbWf.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.1
            hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by fperm)
      obtain ⟨_, _, _, hytLe, _⟩ := hok1 rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          obtain ⟨Pth, hm1Norm, hRejTh⟩ := norm_ro_split
            (A := cell64 (stPtr + 40#64) ytLo ⋆ cell64 (stPtr + 48#64) ytHi ⋆
              array64 ps.pY pb.yWs ⋆ Rmid)
            (R := R) (ptr := thPtr) (ws := thWs) (m := m1)
            (by dsimp only [Rdot] at hm1; fperm hm1) hThRo
          let Rnorm : Mem 64 → Prop := array64 ps.pY pb.yWs ⋆ Rmid ⋆ Pth
          refine head_wp_call (vs := (thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
            (hNorm (thPtr, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m1 _ X
              ⟨thWs, ytLo, ytHi, Rnorm, by dsimp only [Rnorm]; fperm hm1Norm,
                hthL.trans hPn.symm, hnLt58,
                fun ok2 ttLo ttHi m2 hm2Raw hok2 => ?_⟩)
          have hm2' : scrScanMem probPtr stPtr topPtr st0.cert.err_code ttLo ttHi ps pb st0
              sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs sb0.colNormOkBs topRow RprobRest RsbSh
              R m2 := by
            have h2 := hRejTh (cell64 (stPtr + 40#64) ttLo ⋆ cell64 (stPtr + 48#64) ttHi ⋆
                array64 ps.pY pb.yWs ⋆ Rmid) m2
              (by dsimp only [Rnorm] at hm2Raw; fperm hm2Raw)
            dsimp only [scrScanMem, Rmid] at h2 ⊢; unfold Shield at h2
            rw [scrScanCells_split_tmp]; fperm h2
          clear hm2Raw hm1Norm hm1
          cases ok2
          · sym => fsteps; tactic =>
              exact hErrRet 5#64 ttLo ttHi sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs sb0.colNormOkBs _
                hsbWf.2.2.2.1 hsbWf.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.1
                hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by fperm)
          obtain ⟨_, _, _, _, _, httGe⟩ := hok2 rfl
          have hDotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
              (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) = dot P.y θ := by
            unfold dot
            have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                finSum (fun i : Fin n' => f64ValRat (pb.yWs.getD i.val 0#64) *
                  f64ValRat (thWs.getD i.val 0#64)) = finSum (fun i : Fin P.n => P.y i * θ i) := by
              intro n' hnE; subst hnE; exact finSum_congr fun i => by rw [(hVal.hyFin i).2]
            exact hfn ps.n.toNat hPn
          have hNormEq : normSq (fun i : Fin ps.n.toNat => f64ValRat (thWs.getD i.val 0#64)) =
              normSq θ := by
            unfold normSq
            have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                finSum (fun i : Fin n' => ratSq (f64ValRat (thWs.getD i.val 0#64))) =
                finSum (fun i : Fin P.n => ratSq (θ i)) := by intro n' hnE; subst hnE; rfl
            exact hfn ps.n.toNat hPn
          rw [hDotEq] at hytLe; rw [hNormEq] at httGe
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i halfTt hHalfTt
            fcall hSubLo; rename_i dualFit hDualFit
            fsteps_nogrp
            fcall hSqrtHi; rename_i tauHi hTauHi
            fcall hMulHi; rename_i ctHi hCtHi
            ftactic =>
              refine wp_join_same (ts := []) (fun () => True)
                (fun _ () _ => by
                  sym => fsteps_nogrp; tactic =>
                    exact hErrRet 5#64 ttLo ttHi sb0.colNormHiWs sb0.tileF64Ws sb0.cjWs
                      sb0.colNormOkBs _ hsbWf.2.2.2.1 hsbWf.2.2.2.2.1
                      hsbWf.2.2.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by fperm))
                (fun Jnf hJnf => ?_)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hdfF : f64IsFinite dualFit = true :=
                      (f64IsFinite_iff_expMask dualFit).mpr (by assumption)
                    have hctF : f64IsFinite ctHi = true :=
                      (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
                    obtain ⟨_, hHalfF, hdfLe⟩ := hDualFit hdfF
                    obtain ⟨_, _, hHalfLe⟩ := hHalfTt hHalfF
                    have hHalfLe' : f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi ≤
                        f64ValRat halfTt := hHalfLe
                    rw [f64ValRat_half] at hHalfLe'
                    have hdfBd : f64ValRat dualFit ≤ dot P.y θ - (1 / 2 : Rat) * normSq θ := by
                      grind
                    obtain ⟨_, htauF, hctLe⟩ := hCtHi hctF
                    obtain ⟨_, _, htau0, htauSq⟩ := hTauHi htauF
                    have htauNorm : normSq θ ≤ ratSq (f64ValRat tauHi) := Rat.le_trans httGe htauSq
                    have hDone : ∀ (tlo' thi' : BitVec 64) (cnHi' cj' : List (BitVec 64))
                        (cnOk' : List (BitVec 8)) (m' : Mem 64),
                        scrScanMem probPtr stPtr topPtr st0.cert.err_code tlo' thi' ps pb st0
                          cnHi' (sb0.tileF64Ws.set 0 dualFit) cj' cnOk' topRow RprobRest RsbSh R
                          m' →
                        cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p → cj'.length = P.p →
                        ColNormCacheOk P pb cnHi' cnOk' →
                        ScrCjScanInv P ndTop θ P.p cj' → Js () m' := by
                      intro tlo' thi' cnHi' cj' cnOk' m' hm' h1 h2 h3 hCn' hScan'
                      have htfSetL : (sb0.tileF64Ws.set 0 dualFit).length = 128 := by
                        simp [hsbWf.2.2.2.2.2.2.2.2.2.1]
                      have htf0 : (sb0.tileF64Ws.set 0 dualFit).getD 0 0#64 = dualFit := by
                        rw [list_set_getD_eq _ _ _ _ _ (hsbWf.2.2.2.2.2.2.2.2.2.1 ▸ d_true rfl)]
                        simp
                      refine hJoin
                        { st0 with cert := { st0.cert with tmp_lo := tlo', tmp_hi := thi' } }
                        { sb0 with colNormHiWs := cnHi', colNormOkBs := cnOk',
                                   tileF64Ws := sb0.tileF64Ws.set 0 dualFit, cjWs := cj' }
                        m' hPtSelf rfl rfl htc0 rfl rfl rfl rfl rfl rfl rfl
                        (scr_mk_wf hsbWf h1 h2 htfSetL h3)
                        (scr_pack_all (P := P) hSaSplit hm') hCn' ?_
                      dsimp only; rw [htf0]
                      exact cachedDualBound_of_single_cut hdfF hdfBd
                        (fun k hne => hScan' k k.isLt hne)
                    fsplit_wp (scr_j_loop_wp hAddHi hMulHi hSqrtHi hNorm hDotNorm hConj
                      hVal hsbWf hCs hCn0 hPn hPp hnM hpM hStrGeP hthL hThRo htopL hTopGetD
                      htau0 htauNorm hctLe hm2' hPackProb hErrRet hDone)
                · tactic => trivial
                · tactic => trivial

/-! ## 7. Shared Post-Scan Tail (`l0c1_eval_cj_top` + `l0c1_apply_screen_ops` + `cur_pos`) -/

private theorem scr_apply_finish_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr muB nFix pos1 tailW : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 st2 : BwenL0C1StateStruct} {sb0 sb2 : L0C1Bufs} {tol : Rat} {extra : RVec P.p → Prop}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htolNN : 0 ≤ tol)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hnFixLe : nFix.toNat ≤ 2 * P.p) (hPosGe : st0.curPos.toNat ≤ pos1.toNat)
    (hEndFit : pos1.toNat + nFix.toNat + tailW.toNat ≤ certWs.length)
    (hEndNat : (pos1 + nFix + tailW).toNat = pos1.toNat + nFix.toNat + tailW.toNat)
    (hPt20 : L0C1PtEq st2 st0)
    (hpl20 : st2.poolLen = st0.poolLen) (hsp20 : st2.sp = st0.sp) (htc20 : st2.tileCnt = 0#64)
    (hlc20 : st2.leavesChecked = st0.leavesChecked) (hmd20 : st2.minDLo = st0.minDLo)
    (hPhi20 : sb2.poolPHiWs = sb0.poolPHiWs) (hBeta20 : sb2.poolBetaWs = sb0.poolBetaWs)
    (hSa20 : sb2.stackAssignBs = sb0.stackAssignBs) (hSm20 : sb2.stackMmWs = sb0.stackMmWs)
    (hWf20 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb2)
    (hm2 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st2 sb2 ⋆ R) m2)
    (hCn2 : ColNormCacheOk P pb sb2.colNormHiWs sb2.colNormOkBs)
    (hTf22 : sb2.tileF64Ws.getD 2 0#64 = muB)
    (hCb2 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb2.tileF64Ws.getD 0 0#64) sb2.cjWs)
    (hEval2 : EvalCjTopPost P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb2.tileF64Ws.getD 0 0#64) muB st2.cert.D_lo
      sb2.tileF64Ws sb2.tileClGWs sb2.tileMpMaxWs sb2.tileMpCntWs sb2.cjWs sb2.tmpBetaWs)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        0 < st'.sp.toNat ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = pos1.toNat + nFix.toNat + tailW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool tol stack' [] extra ∧
        CachedDualBound P lam0
          (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs (st'.sp.toNat - 1))
          (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
      Q (ok, ()) m') :
    wp Γ Q X (scrApplyFinishSub lam0Ptr compPtr stPtr ps.p nFix pos1 tailW
      (certWPtr + pos1 * 8#64)) m2 := by
  unfold scrApplyFinishSub
  have hFl2 : st2.flags = st0.flags := hPt20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK2 : st2.cardK = st0.cardK := hPt20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM2 : st2.poolM = st0.poolM := hPt20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMd2 : st2.maxDepth = st0.maxDepth := hPt20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNc2 : st2.nComps = st0.nComps := hPt20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStr2 : st2.stride = st0.stride := hPt20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDm2 : st2.deltaMin = st0.deltaMin := hPt20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFixFit : pos1.toNat + nFix.toNat ≤ certWs.length :=
    Nat.le_trans (Nat.le_add_right _ _) hEndFit
  have hFixPtr : certWPtr + pos1 * 8#64 = certWPtr + BitVec.ofNat 64 (8 * pos1.toNat) :=
    scr_ptr_eq rfl (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hFixFit) hclen58)
  let Rscr : Mem 64 → Prop := L0C1ProbMem probPtr ps pb ⋆ R
  have hRoScr : L0C1CertRo st2.flags lam0Ptr compPtr (certWPtr + pos1 * 8#64)
      lam0Ws compWs ((certWs.drop pos1.toNat).take nFix.toNat) Rscr := by
    intro mR hmR
    rcases sep_iff.mp hmR with ⟨mP, mR0, rfl, hdisj, hP, hR0⟩
    obtain ⟨⟨Rl, hRl⟩, hC, ⟨Rw, hRw⟩⟩ := hRo mR0 hR0
    refine ⟨⟨L0C1ProbMem probPtr ps pb ⋆ Rl, by
        have h1 : (L0C1ProbMem probPtr ps pb ⋆ (array64 lam0Ptr lam0Ws ⋆ Rl)) (mP.union mR0) :=
          sep_iff.mpr ⟨mP, mR0, rfl, hdisj, hP, hRl⟩
        fperm h1⟩,
      fun hcd => by
        rw [hFl2] at hcd
        obtain ⟨Rc, hRc⟩ := hC hcd
        exact ⟨L0C1ProbMem probPtr ps pb ⋆ Rc, by
          have h1 : (L0C1ProbMem probPtr ps pb ⋆ (array64 compPtr compWs ⋆ Rc)) (mP.union mR0) :=
            sep_iff.mpr ⟨mP, mR0, rfl, hdisj, hP, hRc⟩
          fperm h1⟩,
      by
        rw [hFixPtr]
        obtain ⟨R', hR'⟩ := array64_slice_ro hRw (off := pos1.toNat) (len := nFix.toNat) hFixFit
        exact ⟨L0C1ProbMem probPtr ps pb ⋆ R', by
          have h1 : (L0C1ProbMem probPtr ps pb ⋆
            (array64 (certWPtr + BitVec.ofNat 64 (8 * pos1.toNat))
              ((certWs.drop pos1.toNat).take nFix.toNat) ⋆ R')) (mP.union mR0) :=
            sep_iff.mpr ⟨mP, mR0, rfl, hdisj, hP, hR'⟩
          fperm h1⟩⟩
  refine head_wp_call
    (vs := (ps.p, lam0Ptr, compPtr, certWPtr + pos1 * 8#64, nFix, stPtr, ())) rfl
    (hApplyScr (ps.p, lam0Ptr, compPtr, certWPtr + pos1 * 8#64, nFix, stPtr, ()) m2 _ X
      ⟨P, lam0Ws, compWs, (certWs.drop pos1.toNat).take nFix.toNat, st2, sb2, tol, extra, Rscr,
        by dsimp only [Rscr]; fperm hm2,
        hRoScr, hVal.hp, hVal.hp1, hVal.hpM, hlam0L, by rw [hFl2]; exact hcompL,
        by rw [List.length_take, List.length_drop]
           exact Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_sub_of_add_le' hFixFit⟩,
        hnFixLe, by rw [hM2, hMd2]; exact hWf20,
        by rw [hStr2]; exact hStrEq, by rw [hK2]; exact hKLe, by rw [hM2]; exact hM1,
        by rw [hM2]; exact hMM, by rw [hpl20, hplEq, hM2],
        by rw [hsp20]; exact hspPos, by rw [hsp20, hMd2]; exact hspLe,
        by rw [hMd2]; exact hmdLe, htc20, htolNN, by rw [hTf22]; exact hmuF,
        by rw [hTf22]; exact hmuNN,
        ⟨by rw [hFl2, hNc2]; exact hValid, hlam0Fin,
          by rw [hFl2, hK2, hDm2, hM2, hPhi20, hBeta20, hpl20, hStr2, hSa20, hSm20, hsp20]
             exact hInv0,
          by rw [hStr2, hSa20, hSm20, hsp20]; exact hCb2,
          by rw [hFl2, hNc2, hK2, hM2, hStr2, hSa20, hSm20, hsp20, hPhi20, hTf22]
             exact hEval2⟩,
        fun ok3 st3 sb3 m3 hPt3 hpl3 hsp3 htc3 _ hlc3 hmd3 hPhi3 hBeta3 hCnH3 hCnO3
          _ _ hWf3 hm3 hPost3 => ?_⟩)
  have hPt30 := l0c1PtEq_trans hPt3 hPt20
  have hWf30 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb3 := by
    rw [← hM2, ← hMd2]; exact hWf3
  have hm3' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st3 sb3 ⋆ R) m3 := by
    dsimp only [Rscr] at hm3; fperm hm3
  have hpl30 : st3.poolLen = st0.poolLen := hpl3.trans hpl20
  have hsp30 : st3.sp = st0.sp := hsp3.trans hsp20
  have hlc30 : st3.leavesChecked = st0.leavesChecked := hlc3.trans hlc20
  have hmd30 : st3.minDLo = st0.minDLo := hmd3.trans hmd20
  have hPhi30 : sb3.poolPHiWs = sb0.poolPHiWs := hPhi3.trans hPhi20
  have hBeta30 : sb3.poolBetaWs = sb0.poolBetaWs := hBeta3.trans hBeta20
  cases ok3
  · dsimp only; rw [wp_jnz]; refine ⟨(fun h => nomatch h), fun _ => ?_⟩; rw [wp_ret]
    exact hQ false st3 sb3 m3 hPt30 hpl30 hsp30 htc3 hlc30 hmd30 hPhi30 hBeta30 hWf30 hm3'
      (fun h => nomatch h)
  obtain ⟨hInv3, hCb3⟩ := hPost3 rfl
  have hm3s := scr_state_unpack_hdr hm3'
  clear hm3 hm3' hm2
  sym => fsteps_nogrp; tactic =>
    exact hQ true { st3 with curPos := pos1 + nFix + tailW } sb3 _
      hPt30 hpl30 hsp30 htc3 hlc30 hmd30 hPhi30 hBeta30 hWf30
      (scr_state_pack_curpos (by fperm))
      fun _ =>
        ⟨by rw [hsp30]; exact hspPos,
         hEndNat ▸ Nat.le_trans hPosGe (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
         hEndNat ▸ hclenEq.symm ▸ hEndFit,
         hEndNat,
         by rw [hCnH3, hCnO3]; exact hCn2,
         by rw [hFl2, hK2, hDm2, hM2] at hInv3; exact hInv3,
         hCb3⟩

private theorem scr_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr muB nFix pos1 tailW : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 st1 : BwenL0C1StateStruct} {sb0 sb1 : L0C1Bufs} {tol : Rat} {extra : RVec P.p → Prop}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htolNN : 0 ≤ tol)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hnFixLe : nFix.toNat ≤ 2 * P.p)
    (hPosGe : st0.curPos.toNat ≤ pos1.toNat)
    (hEndFit : pos1.toNat + nFix.toNat + tailW.toNat ≤ certWs.length)
    (hEndNat : (pos1 + nFix + tailW).toNat = pos1.toNat + nFix.toNat + tailW.toNat)
    (hPt1 : L0C1PtEq st1 st0)
    (hpl1 : st1.poolLen = st0.poolLen) (hsp1 : st1.sp = st0.sp) (htc1 : st1.tileCnt = 0#64)
    (hlc1 : st1.leavesChecked = st0.leavesChecked) (hmd1 : st1.minDLo = st0.minDLo)
    (hPhi1 : sb1.poolPHiWs = sb0.poolPHiWs) (hBeta1 : sb1.poolBetaWs = sb0.poolBetaWs)
    (hSa1 : sb1.stackAssignBs = sb0.stackAssignBs) (hSm1 : sb1.stackMmWs = sb0.stackMmWs)
    (hWf1 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1)
    (hm1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sb1 ⋆ R) m1)
    (hCn1 : ColNormCacheOk P pb sb1.colNormHiWs sb1.colNormOkBs)
    (hCb1 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb1.tileF64Ws.getD 0 0#64) sb1.cjWs)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        0 < st'.sp.toNat ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = pos1.toNat + nFix.toNat + tailW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool tol stack' [] extra ∧
        CachedDualBound P lam0
          (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs (st'.sp.toNat - 1))
          (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
      Q (ok, ()) m') :
    wp Γ Q X (scrTailSub probPtr lam0Ptr compPtr stPtr ps.p muB nFix pos1 tailW
      (certWPtr + pos1 * 8#64)) m1 := by
  unfold scrTailSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hDualRo := certRo_to_dualRo hRo
  have hFl1 : st1.flags = st0.flags := hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK1 : st1.cardK = st0.cardK := hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM1' : st1.poolM = st0.poolM := hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMd1 : st1.maxDepth = st0.maxDepth := hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNc1 : st1.nComps = st0.nComps := hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStr1 : st1.stride = st0.stride := hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwfTop : L0C1NodeWf st0.flags compId
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) := by
    have hcons := scr_stack_cons (p := P.p) (stride := st0.stride.toNat)
      (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hspPos
    rw [hcons] at hInv0
    exact hInv0.2.1 _ List.mem_cons_self
  have hPoolMFin : f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true :=
    (hPoolFin (st0.poolM.toNat - 1) (hplEq.symm ▸ Nat.sub_lt hM1 (d_true rfl))).1
  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, muB, stPtr, ())) rfl
    (hEvalCj (probPtr, lam0Ptr, compPtr, muB, stPtr, ()) m1 _ X
      ⟨ps, pb, P, lam0Ws, compWs, st1, sb1, R, hm1,
      by rw [hFl1]; exact hDualRo, hVal, hlam0L, by rw [hFl1]; exact hcompL,
      by rw [hM1', hMd1]; exact hWf1, by rw [hStr1]; exact hStrEq,
      by rw [hK1]; exact hKLe, by rw [hM1']; exact hM1, by rw [hM1']; exact hMM,
      by rw [hpl1, hplEq, hM1'], by rw [hsp1]; exact hspPos,
      by rw [hsp1, hMd1]; exact hspLe, by rw [hMd1]; exact hmdLe, hmuF, hmuNN, hCb1.1,
      by rw [hPhi1, hM1']; exact hPoolMFin,
      ⟨by rw [hFl1, hNc1]; exact hValid, hlam0Fin,
        by rw [hFl1, hStr1, hSa1, hSm1, hsp1]; exact hwfTop⟩,
      fun ok2 st2 sb2 m2 hPt2 hpl2 hsp2 htc2 _ hlc2 hmd2 hPhi2 hBeta2 hCnH2 hCnO2
        hSa2 hSm2 hCj2 hWf2 hm2 hPost2 => ?_⟩)
  have hPt20 := l0c1PtEq_trans hPt2 hPt1
  have hWf20 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb2 := by
    rw [← hM1', ← hMd1]; exact hWf2
  have hpl20 : st2.poolLen = st0.poolLen := hpl2.trans hpl1
  have hsp20 : st2.sp = st0.sp := hsp2.trans hsp1
  have htc20 : st2.tileCnt = 0#64 := htc2.trans htc1
  have hlc20 : st2.leavesChecked = st0.leavesChecked := hlc2.trans hlc1
  have hmd20 : st2.minDLo = st0.minDLo := hmd2.trans hmd1
  have hPhi20 : sb2.poolPHiWs = sb0.poolPHiWs := hPhi2.trans hPhi1
  have hBeta20 : sb2.poolBetaWs = sb0.poolBetaWs := hBeta2.trans hBeta1
  have hSa20 : sb2.stackAssignBs = sb0.stackAssignBs := hSa2.trans hSa1
  have hSm20 : sb2.stackMmWs = sb0.stackMmWs := hSm2.trans hSm1
  cases ok2
  · dsimp only; rw [wp_jnz]; refine ⟨(fun h => nomatch h), fun _ => ?_⟩; rw [wp_ret]
    exact hQ false st2 sb2 m2 hPt20 hpl20 hsp20 htc20 hlc20 hmd20 hPhi20 hBeta20 hWf20 hm2
      (fun h => nomatch h)
  have hEval2' := (hPost2 rfl).2
  have hEval2 : EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
      st0.poolM.toNat compId
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb1.tileF64Ws.getD 0 0#64) muB st2.cert.D_lo
      sb2.tileF64Ws sb2.tileClGWs sb2.tileMpMaxWs sb2.tileMpCntWs sb2.cjWs sb2.tmpBetaWs := by
    rwa [hFl1, hNc1, hK1, hM1', hStr1, hSa1, hSm1, hsp1, hPhi1] at hEval2'
  have hTf02 : sb2.tileF64Ws.getD 0 0#64 = sb1.tileF64Ws.getD 0 0#64 := hEval2.2.2.2.2.1
  have hTf22 : sb2.tileF64Ws.getD 2 0#64 = muB := hEval2.2.2.2.2.2.1
  have hCb2 : CachedDualBound P lam0
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb2.tileF64Ws.getD 0 0#64) sb2.cjWs := by rw [hTf02, hCj2]; exact hCb1
  have hCn2 : ColNormCacheOk P pb sb2.colNormHiWs sb2.colNormOkBs := by
    rw [hCnH2, hCnO2]; exact hCn1
  have hEval2'' : EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
      st0.poolM.toNat compId
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb2.tileF64Ws.getD 0 0#64) muB st2.cert.D_lo
      sb2.tileF64Ws sb2.tileClGWs sb2.tileMpMaxWs sb2.tileMpCntWs sb2.cjWs sb2.tmpBetaWs := by
    rw [hTf02]; exact hEval2
  dsimp only; rw [wp_jnz]; refine ⟨fun _ => ?_, (fun h => nomatch h)⟩
  exact scr_apply_finish_wp hApplyScr hRo hVal hlam0L hcompL hclenEq hclen58
    hStrEq hKLe hM1 hMM hplEq hspPos hspLe hmdLe htolNN hValid hlam0Fin hInv0
    hmuF hmuNN hnFixLe hPosGe hEndFit hEndNat hPt20 hpl20 hsp20 htc20 hlc20 hmd20
    hPhi20 hBeta20 hSa20 hSm20 hWf20 hm2 hCn2 hTf22 hCb2 hEval2'' hQ

/-! ## 8. Post-Guard Dispatcher (`if (!is_rescr) { scan }`, then `scr_tail_wp`) -/

private theorem scr_after_guards_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr muB nFix pos1 tailW : BitVec 64}
    {isRescr : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat} {extra : RVec P.p → Prop}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htc0 : st0.tileCnt = 0#64) (htolNN : 0 ≤ tol)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hRescrCb : certWs.getD (st0.curPos.toNat - 1) 0#64 = 12#64 → 0 < st0.sp.toNat →
      CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs)
    (hIsRescrEq : isRescr = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 12#64))
    (hTailEq : tailW = if isRescr then 0#64 else ps.n)
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hnFixLe : nFix.toNat ≤ 2 * P.p) (hPosGe : st0.curPos.toNat ≤ pos1.toNat)
    (hEndFit : pos1.toNat + nFix.toNat + tailW.toNat ≤ certWs.length)
    (hEndNat : (pos1 + nFix + tailW).toNat = pos1.toNat + nFix.toNat + tailW.toNat)
    (hm0 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m0)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        0 < st'.sp.toNat ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = pos1.toNat + nFix.toNat + tailW.toNat ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool tol stack' [] extra ∧
        CachedDualBound P lam0
          (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs (st'.sp.toNat - 1))
          (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
      Q (ok, ()) m') :
    wp Γ Q X (scrAfterGuardsSub probPtr lam0Ptr compPtr certWPtr stPtr ps.n ps.p isRescr
      muB nFix pos1 tailW) m0 := by
  unfold scrAfterGuardsSub
  let ndTop := decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group_eb (ts := [])
        (fun () m1 =>
          ∃ (st1 : BwenL0C1StateStruct) (sb1 : L0C1Bufs),
            L0C1PtEq st1 st0 ∧
            st1.poolLen = st0.poolLen ∧ st1.sp = st0.sp ∧ st1.tileCnt = 0#64 ∧
            st1.curPos = st0.curPos ∧ st1.leavesChecked = st0.leavesChecked ∧
            st1.minDLo = st0.minDLo ∧
            sb1.poolPHiWs = sb0.poolPHiWs ∧ sb1.poolBetaWs = sb0.poolBetaWs ∧
            sb1.stackAssignBs = sb0.stackAssignBs ∧ sb1.stackMmWs = sb0.stackMmWs ∧
            L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1 ∧
            (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sb1 ⋆ R) m1 ∧
            ColNormCacheOk P pb sb1.colNormHiWs sb1.colNormOkBs ∧
            CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) ndTop
              (sb1.tileF64Ws.getD 0 0#64) sb1.cjWs)
        (fun Js hJs => ?_)
        (fun _ () m1 ⟨st1, sb1, hPt1, hpl1, hsp1, htc1, _, hlc1, hmd1, hPhi1, hBeta1, hSa1,
          hSm1, hWf1, hm1, hCn1, hCb1⟩ => by
          fsplit_wp (scr_tail_wp hEvalCj hApplyScr hRo hVal hlam0L hcompL hclenEq hclen58
            hStrEq hKLe hM1 hMM hplEq hspPos hspLe hmdLe htolNN hPoolFin hValid hlam0Fin
            hInv0 hmuF hmuNN hnFixLe hPosGe hEndFit hEndNat hPt1 hpl1 hsp1 htc1 hlc1 hmd1
            hPhi1 hBeta1 hSa1 hSm1 hWf1 hm1 hCn1 hCb1 hQ))
      cases hR : isRescr
      · -- `isRescr = false`: run single-cut scan (`scr_scan_wp`)!
        have hTailN : tailW.toNat = P.n := by rw [hTailEq, hR]; exact hVal.hn
        have hThFit : pos1.toNat + nFix.toNat + P.n ≤ certWs.length := hTailN ▸ hEndFit
        rw [wp_jnz]; refine ⟨(fun h => nomatch h), fun _ => ?_⟩
        exact scr_scan_wp hAddHi hSubLo hMulHi hSqrtHi hDot hNorm hDotNorm hConj
          hRo hVal hsbWf hStrEq hspPos hspLe hmdLe htc0 hCs hCn0 hclen58 hThFit hm0
          (fun st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hm' =>
            hQ false st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hm' (fun h => nomatch h))
          (fun st1 sb1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hm1 hCn1 hCb1 =>
            hJs () m1 ⟨st1, sb1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
              hm1, hCn1, hCb1⟩)
      · -- `isRescr = true`: reuse cached `CachedDualBound` directly!
        have hTag12 : certWs.getD (st0.curPos.toNat - 1) 0#64 = 12#64 := by
          rw [hR] at hIsRescrEq; exact beq_iff_eq.mp hIsRescrEq.symm
        sym => fsteps_nogrp; tactic =>
          exact ⟨st0, sb0, l0c1PtEq_refl st0, rfl, rfl, htc0, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            hsbWf, hm0, hCn0, hRescrCb hTag12 hspPos⟩

/-! ## 9. Main Theorem: `l0c1_screen_top_wp` -/

public section

/-- WP soundness of `l0c1_screen_top` (`bwen_l0_card_checker.h:967-1026`, `<= std3`). -/
theorem l0c1_screen_top_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" ivDotNormF64FinSpec)
    (hConj : Γ.Has "l0c1_coord_conj_hi" l0c1CoordConjHiSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec) :
    ∀ xs m Q X, l0c1ScreenTopSpec xs m Q X →
      Func.wp Γ l0c1_screen_top_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, tol, extra, R, hm0, hRo, hVal, hlam0L, hcompL,
     hclenEq, hclen58, hcur1, hcurLe, hWf0, hStrEq, hKLe, hM1, hMM, _hplLe, hspLe, hmdLe,
     htc0, htolNN, hCs, hCn0, hPoolFin, ⟨hValid, hlam0Fin, hInv0, hRescrCb⟩, hQ⟩
  unfold Func.wp l0c1_screen_top_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hPtSelf := l0c1PtEq_refl st0
  obtain ⟨Rw0, hmRw0⟩ :=
    (certRo_lift (m := mem) (P := L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0)
      (fperm% hm0) hRo).2.2
  have hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆
      scrHdrCells stPtr st0 st0.cert.err_code st0.curPos ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
        array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
        array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
        array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
        array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ R)) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm0
    rw [l0c1StMem_split_hdr] at hm0; unfold Shield; fperm hm0
  have hErr0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
        scrHdrCells stPtr st0 errC st0.curPos ⋆
        Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
          array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
          array64 ps.pHi pb.hiWs ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
          array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
          array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
          array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
          array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
          array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
          array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
          array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ R)) m' →
      Q (false, ()) m' := by
    intro errC m' hm'
    have hPack : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m' := by
      unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
      rw [← l0c1StMem_join_hdr]; unfold Shield at hm'; fperm hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := errC } } sb0 m'
      hPtSelf rfl rfl htc0 rfl rfl rfl rfl hWf0 hPack (fun h => nomatch h)
  -- Guard 1 (`||` join): `sp == 0 || pool_len != pool_M || pos == 0 || pos + 2 > clen_w`
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_same (ts := []) (fun () => True)
      (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hErr0 8#64 _ (by fperm))
      (fun Je1 hJe1 => ?_)
    sym =>
      fsteps_nogrp
      · tactic => trivial
      · tactic => trivial
      · tactic => trivial
      · ftactic =>
          have hspPos : 0 < st0.sp.toNat :=
            Nat.pos_of_ne_zero fun h => (by assumption : st0.sp ≠ 0#64) (BitVec.eq_of_toNat_eq h)
          have hplEq : st0.poolLen = st0.poolM := by assumption
          have hcurLt58 : st0.curPos.toNat < 2 ^ 58 :=
            Nat.lt_of_le_of_lt (hclenEq ▸ hcurLe) hclen58
          have hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 :=
            bv64_add_toNat_of_lt
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hcurLt58) 2) (d_true rfl))
          have hpos2Le : st0.curPos.toNat + 2 ≤ certWs.length := hclenEq ▸ hc
          have hpos2Lt58 : st0.curPos.toNat + 2 < 2 ^ 58 := Nat.lt_of_le_of_lt hpos2Le hclen58
          have hcpLt1 : st0.curPos.toNat + 1 < certWs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) _) hpos2Le
          have hcpLt0 : st0.curPos.toNat < certWs.length := Nat.lt_trans (Nat.lt_succ_self _) hcpLt1
          have hcpM1Lt : st0.curPos.toNat - 1 < certWs.length :=
            Nat.lt_trans (Nat.sub_lt hcur1 (d_true rfl)) hcpLt0
          have htagEq : certWs[st0.curPos.toNat - 1]'hcpM1Lt =
              certWs.getD (st0.curPos.toNat - 1) 0#64 :=
            getElem_eq_getD certWs 0#64 hcpM1Lt rfl
          let isRescr := (certWs[st0.curPos.toNat - 1]'hcpM1Lt == 12#64)
          have hIsRescrEq : isRescr = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 12#64) := by
            dsimp only [isRescr]; rw [htagEq]
          -- Join `tail_w = is_rescr ? 0 : n`
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_same (ts := [i64])
              (fun (tailW, ()) => tailW = if isRescr then 0#64 else ps.n)
              (fun _ (tailW, ()) hTailEq => ?_)
              (fun Jt hJt => by
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have h12 : certWs[st0.curPos.toNat - 1]'hcpM1Lt = 12#64 := by assumption
                      simp [isRescr, h12]
                  · tactic =>
                      have h12 : certWs[st0.curPos.toNat - 1]'hcpM1Lt ≠ 12#64 := by assumption
                      simp [isRescr, h12])
            have hTailLe : tailW.toNat ≤ P.n := by
              rw [hTailEq]
              by_cases hr : isRescr = true
              · simp only [hr]; exact Nat.zero_le _
              · simp only [hr, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_of_eq hPn
            -- Guard 2 (`||` join): `!is_finite(mu) || !(mu >= 0) || n_fix == 0 || ...`
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_same (ts := []) (fun () => True)
                (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hErr0 8#64 _ (by fperm))
                (fun Je2 hJe2 => ?_)
              sym =>
                fsteps_nogrp
                · tactic => trivial
                · tactic => trivial
                · tactic => trivial
                · ftactic =>
                    have hmuF : f64IsFinite (certWs[st0.curPos.toNat]'hcpLt0) = true :=
                      (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hmuNN : 0 ≤ f64ValRat (certWs[st0.curPos.toNat]'hcpLt0) :=
                      f64Ge_zero_of_cmp hmuF (by assumption)
                    have h2p : (2#64 * ps.p).toNat = 2 * P.p := by
                      rw [← hPp]
                      exact bv64_mul_toNat_of_lt
                        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hPp ▸ hpM)) (d_true rfl))
                    have hnFixRaw : (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat ≤
                        (2#64 * ps.p).toNat := by assumption
                    have hnFixLe : (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat ≤ 2 * P.p :=
                      h2p ▸ hnFixRaw
                    have hnFix2p : (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat ≤ 2 * l0c1MaxP :=
                      Nat.le_trans hnFixLe (Nat.mul_le_mul_left 2 hpM)
                    have hSumLt64 : (st0.curPos + 2#64).toNat +
                        (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat < 2 ^ 64 :=
                      hcur2 ▸ Nat.lt_of_le_of_lt
                        (Nat.add_le_add (Nat.le_of_lt hpos2Lt58) hnFix2p) (d_true rfl)
                    have hSumNF : (st0.curPos + 2#64 +
                        certWs[st0.curPos.toNat + 1]'hcpLt1).toNat =
                        (st0.curPos + 2#64).toNat +
                          (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat :=
                      bv64_add_toNat_of_lt hSumLt64
                    have hEndLt64 : st0.curPos.toNat + 2 +
                        (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat + tailW.toNat < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt
                        (Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt hpos2Lt58) hnFix2p)
                          (Nat.le_trans hTailLe hnM)) (d_true rfl)
                    have hEndNat : (st0.curPos + 2#64 +
                        certWs[st0.curPos.toNat + 1]'hcpLt1 + tailW).toNat =
                        (st0.curPos + 2#64).toNat +
                          (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat + tailW.toNat := by
                      rw [bv64_add_toNat_of_lt (hSumNF ▸ hcur2 ▸ hEndLt64), hSumNF]
                    have hEndFit : (st0.curPos + 2#64).toNat +
                        (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat +
                        tailW.toNat ≤ certWs.length := by
                      rw [Nat.mod_eq_of_lt hEndLt64, hclenEq] at hc
                      exact hcur2.symm ▸ hc
                    have hPosGe : st0.curPos.toNat ≤ (st0.curPos + 2#64).toNat :=
                      hcur2 ▸ Nat.le_add_right _ 2
                    have hQScr : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
                        (m' : Mem 64),
                        L0C1PtEq st' st0 →
                        st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = 0#64 →
                        st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
                        sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
                        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
                        (ok = true →
                          0 < st'.sp.toNat ∧
                          st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
                          st'.curPos.toNat = (st0.curPos + 2#64).toNat +
                            (certWs[st0.curPos.toNat + 1]'hcpLt1).toNat + tailW.toNat ∧
                          ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
                          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
                          let compId : Fin P.p → Nat := fun k =>
                            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
                          let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
                          let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs
                            sb'.stackMmWs st'.sp.toNat
                          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
                            compId st0.poolM.toNat pool tol stack' [] extra ∧
                          CachedDualBound P lam0
                            (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
                              (st'.sp.toNat - 1))
                            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
                        Q (ok, ()) m' := by
                      intro ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf hm' hok
                      refine hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 hwf hm' fun ht => ?_
                      obtain ⟨c0, c1, c2, cEq, c3, c4, c5⟩ := hok ht
                      refine ⟨c0, c1, c2, fun htag => ?_, c3, c4, c5⟩
                      have hnfEq : certWs[st0.curPos.toNat + 1]'hcpLt1 =
                          certWs.getD (st0.curPos.toNat + 1) 0#64 :=
                        getElem_eq_getD certWs 0#64 hcpLt1 rfl
                      rcases htag with h11 | h12
                      · have hrF : isRescr = false := by rw [hIsRescrEq, h11]; decide
                        rw [hTailEq, hrF] at cEq
                        simp only [Bool.false_eq_true, ↓reduceIte, hPn] at cEq
                        rw [h11, cEq, hcur2, hnfEq]
                        simp [l0c1OpBodyWords, Nat.add_assoc]
                      · have hrT : isRescr = true := by rw [hIsRescrEq, h12]; decide
                        rw [hTailEq, hrT] at cEq; simp only [↓reduceIte] at cEq
                        have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
                        rw [h12, cEq, hcur2, hnfEq, h0n]
                        simp [l0c1OpBodyWords, Nat.add_zero, Nat.add_assoc]
                    fsplit_wp (scr_after_guards_wp hAddHi hSubLo hMulHi hSqrtHi hDot hNorm
                      hDotNorm hConj hEvalCj hApplyScr hRo hVal hlam0L hcompL hclenEq hclen58
                      hWf0 hStrEq hKLe hM1 hMM hplEq hspPos hspLe hmdLe htc0 htolNN hCs hCn0
                      hPoolFin hValid hlam0Fin hInv0 hRescrCb hIsRescrEq hTailEq hmuF hmuNN
                      hnFixLe hPosGe hEndFit hEndNat hm0 hQScr)
                · tactic => trivial
                · tactic => trivial

end

#assert_std3 l0c1_screen_top_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTop
