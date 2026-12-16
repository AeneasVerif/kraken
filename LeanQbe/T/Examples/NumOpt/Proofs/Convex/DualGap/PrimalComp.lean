/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalRegComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalFitComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.PrimalComp`: Completeness WP Proof for `bwen_primal_upper` (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalRegComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

private def PuRegWp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (betaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Prop :=
  ∀ (j3 r2_hi : BitVec 64) (rWs3 aWs3 : List (BitVec 64))
    (outJ : BwenCertOutStruct) (mJoin : Mem 64),
    rWs3.length = P.n → aWs3.length = P.n → f64IsFinite r2_hi = true →
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    normSq (B.res β) ≤ f64ValRat r2_hi →
    f64ValRat r2_hi ≤ normSq (B.res β) +
      (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
      (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 →
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin →
    wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) mJoin

private c0_subexpr! puColTier1Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! puColTier3Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private theorem lane_splatV4 (x : BitVec 64) (l : Fin 4) :
    lane 2 (((x, x), (x, x)) : Val (Ty.vec 2 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega

private theorem lane_splatV8 (x : BitVec 64) (l : Fin 8) :
    lane 3 ((((x, x), (x, x)), ((x, x), (x, x))) : Val (Ty.vec 3 f64)) l.val = x := by
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => omega

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem array64_replace_slice {a : BitVec 64} {xs ys : List (BitVec 64)} {off len : Nat}
    (hfit : off + len ≤ xs.length) (hylen : ys.length = len) :
    array64 a (xs.take off ++ ys ++ xs.drop (off + len)) =
      (array64 (a + BitVec.ofNat 64 (8 * off)) ys ⋆
        (array64 a (xs.take off) ⋆
          array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)))) := by
  have h1 : (xs.take off).length = off := List.length_take_of_le (by omega)
  rw [array64_append, array64_append, h1, List.length_append, h1, hylen]
  funext m; exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem a8 (a i : BitVec 64) : a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) :=
  addr_mul8 a i i.toNat rfl

private theorem a8o (a i : BitVec 64) (k : Nat) :
    a + i * 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (i.toNat + k)) := by
  rw [a8 a i, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem a8a (a i : BitVec 64) (k : Nat) (h : i.toNat + k < 2 ^ 64) :
    a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) :=
  addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem ldV {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) := by
  rw [hp]; rw [array64_slice_out a xs off (2 ^ d) hi, sep_assoc] at h
  exact loadVal_vecF64_of_array64 h (by simp; omega) hw

private theorem stV {Γ : Env} {rs : List Ty} {d : Nat} {Q : Post rs} {X : XPost} (a : BitVec 64)
    (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} (v : Val (Ty.vec d f64))
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m', (array64 a (xs.take off ++ vecF64ToList d v ++ xs.drop (off + 2 ^ d)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := Ty.vec d f64) (Arg.var v) (Arg.var p) cont) m := by
  rw [array64_slice_out a xs off (2 ^ d) hi, sep_assoc] at h
  have hlen : ((xs.drop off).take (2 ^ d)).length = 2 ^ d := by simp; omega
  refine ⟨hp ▸ storeOk_vecF64_of_array64 h hlen hw, hk _ ?_⟩
  dsimp only [Arg.val]; rw [hp, array64_replace_slice hi (vecF64ToList_length d v), sep_assoc]
  exact storeMem_vecF64_array64 h hlen hw v

private theorem ldF (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p = a + BitVec.ofNat 64 (8 * off))
    (h : (array64 a xs ⋆ R) m) (hi : off < xs.length) : loadVal m f64 p = some xs[off] := by
  rw [hp]; rw [array64_focus a xs hi, sep_assoc] at h; exact loadVal_cell (t := f64) (by decide) h

private theorem stF {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} (a : BitVec 64) (off : Nat)
    {p : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont rs} (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ R) m)
    (hi : off < xs.length)
    (hk : ∀ m', (array64 a (xs.set off v) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) (Arg.var v) (Arg.var p) cont) m := by
  rw [array64_focus a xs hi, sep_assoc] at h
  obtain ⟨h1, h2⟩ := store_cell (t := f64) v (by decide) h
  exact ⟨hp ▸ h1, hk _ (by dsimp only [Arg.val]; rw [hp, array64_set a xs hi, sep_assoc]; exact h2)⟩

private def ColTierHyp (P : UnifiedProb) (β : RVec P.p) (M_y M_X M_β : Rat)
    (j nnz : Nat) (n bj : BitVec 64) (xjWs : List (BitVec 64)) : Prop :=
  n.toNat = P.n ∧ P.n < 2 ^ 64 ∧ ∃ (hj : j < P.p), nnz + 1 ≤ bwenMaxDim ∧
    ∃ (_ : xjWs.length = P.n), 0 ≤ M_y ∧ 0 ≤ M_X ∧ 0 ≤ M_β ∧
    M_y ≤ pow2Z 200 ∧ M_X ≤ pow2Z 200 ∧ M_β ≤ pow2Z 200 ∧
    (∀ (idx : Nat) (hi : idx < P.n), f64IsFinite (xjWs[idx]'(by omega)) = true ∧
      f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j, hj⟩) ∧
    f64IsFinite bj = true ∧ f64ValRat bj = β ⟨j, hj⟩ ∧
    (∀ idx : Fin P.n, (P.X idx ⟨j, hj⟩).abs ≤ M_X) ∧ (β ⟨j, hj⟩).abs ≤ M_β

private theorem pu_col_tier1_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64} {Jtail : Cont [i64]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier1Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  rcases H with ⟨hPn, _, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd, hxjGet, hbF,
    hgbj, hxBd, hbBd⟩
  unfold puColTier1Sub; let n16 := P.n - P.n % 16; let n8 := P.n - P.n % 8
  have hw : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  have hn16 : (n &&& ~~~15#64).toNat = n16 := by
    dsimp only [n16]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n16 ∧ k.toNat % 16 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n16 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod16, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n16 := hn16 ▸ hkLt0
    have hk16 : (k + 16).toNat = k.toNat + 16 := bv64_add_toNat k 16 (by dsimp; omega)
    fsteps_straight
    refine wp_ld (ldV (d := 3) xjPtr k.toNat (a8 _ k) (fperm% hm3a) (by omega) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV (d := 3) work2nPtr k.toNat (a8 _ k) (fperm% hm3a) (by omega) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV (d := 3) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3a) (by omega) hw fun _ hmR0 => ?_
    fsteps_straight
    refine wp_ld (ldV (d := 3) aPtr k.toNat (a8 _ k) (fperm% hmR0) (by omega) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV (d := 3) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (by omega) hw fun _ hmA0 => ?_
    fsteps_straight
    have hS0 := primalResColComp_stepVec (d := 3) hjLt3 (by omega) hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV (d := 3) xjPtr (k.toNat + 8) (a8o _ k 8) (fperm% hmA0) (by omega) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV (d := 3) work2nPtr (k.toNat + 8) (a8o _ k 8) (fperm% hmA0) (by omega) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV (d := 3) work2nPtr (k.toNat + 8) r1 (a8o _ k 8) (fperm% hmA0) (by omega) hw
      fun _ hmR1 => ?_
    fsteps_straight
    refine wp_ld (ldV (d := 3) aPtr (k.toNat + 8) (a8o _ k 8) (fperm% hmR1) (by omega) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV (d := 3) aPtr (k.toNat + 8) a1 (a8o _ k 8) (fperm% hmR1) (by omega) hw
      fun _ hmA1 => ?_
    fsteps_straight
    have hS1 := primalResColComp_stepVec (d := 3) hjLt3 (by omega) hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hS0 hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj) hp1 hr1 ha1
    exact ih3a (k + 16, ()) _ (by dsimp only; rw [hk16]; omega)
      ⟨by omega, by omega, _, _,
        (show (k + 16 : BitVec 64).toNat = k.toNat + 8 + 8 by omega) ▸ hS1, fperm% hmA1⟩
  · have hkEq : k.toNat = n16 := by rw [hn16] at hkGe0; omega
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (k, ()) m3b => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
        ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
      (fun (k, ()) => n8 - k.toNat)
      (fun J3b hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨by omega, by omega, rW, aW, hCol, hm3a⟩)
      (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
    clear hm3a; rcases hinv3b with ⟨hkLe2, hkMod8, rW2, aW2, hCol2, hm3b⟩
    have hrW2L := hCol2.1; have haW2L := hCol2.2.1; fguard => hkLt20 hkGe20
    · have hkLt : k.toNat < n8 := hn8 ▸ hkLt20
      have hk8 : (k + 8).toNat = k.toNat + 8 := bv64_add_toNat k 8 (by dsimp; omega)
      fsteps_straight
      refine wp_ld (ldV (d := 3) xjPtr k.toNat (a8 _ k) (fperm% hm3b) (by omega) hw) ?_
      fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
      refine wp_ld (ldV (d := 3) work2nPtr k.toNat (a8 _ k) (fperm% hm3b) (by omega) hw) ?_
      fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
      refine stV (d := 3) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3b) (by omega) hw fun _ hmR0 => ?_
      fsteps_straight
      refine wp_ld (ldV (d := 3) aPtr k.toNat (a8 _ k) (fperm% hmR0) (by omega) hw) ?_
      fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
      refine stV (d := 3) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (by omega) hw fun _ hmA0 => ?_
      fsteps_straight
      have hS0 := primalResColComp_stepVec (d := 3) hjLt3 (by omega) hnnzM hxjWsL hMy0 hMX0 hMβ0
        hMyBd hMXBd hMβBd hCol2 hxjGet hbF hgbj hxBd hbBd (lane_splatV8 bj) hp0 hr0 ha0
      exact ih3b (k + 8, ()) _ (by dsimp only; rw [hk8]; omega)
        ⟨by omega, by omega, _, _, hk8.symm ▸ hS0, fperm% hmA0⟩
    · fsteps_straight; exact hJtail k rW2 aW2 m3b (by omega) hCol2 hm3b

private theorem pu_col_tier2_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64} {Jtail : Cont [i64]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier2Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  rcases H with ⟨hPn, _, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd, hxjGet, hbF,
    hgbj, hxBd, hbBd⟩
  unfold puColTier2Sub; let n8 := P.n - P.n % 8; let n4 := P.n - P.n % 4
  have hw : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n8 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod8, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n8 := hn8 ▸ hkLt0
    have hk8 : (k + 8).toNat = k.toNat + 8 := bv64_add_toNat k 8 (by dsimp; omega)
    fsteps_straight
    refine wp_ld (ldV (d := 2) xjPtr k.toNat (a8 _ k) (fperm% hm3a) (by omega) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV (d := 2) work2nPtr k.toNat (a8 _ k) (fperm% hm3a) (by omega) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV (d := 2) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3a) (by omega) hw fun _ hmR0 => ?_
    fsteps_straight
    refine wp_ld (ldV (d := 2) aPtr k.toNat (a8 _ k) (fperm% hmR0) (by omega) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV (d := 2) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (by omega) hw fun _ hmA0 => ?_
    fsteps_straight
    have hS0 := primalResColComp_stepVec (d := 2) hjLt3 (by omega) hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV (d := 2) xjPtr (k.toNat + 4) (a8o _ k 4) (fperm% hmA0) (by omega) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV (d := 2) work2nPtr (k.toNat + 4) (a8o _ k 4) (fperm% hmA0) (by omega) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV (d := 2) work2nPtr (k.toNat + 4) r1 (a8o _ k 4) (fperm% hmA0) (by omega) hw
      fun _ hmR1 => ?_
    fsteps_straight
    refine wp_ld (ldV (d := 2) aPtr (k.toNat + 4) (a8o _ k 4) (fperm% hmR1) (by omega) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV (d := 2) aPtr (k.toNat + 4) a1 (a8o _ k 4) (fperm% hmR1) (by omega) hw
      fun _ hmA1 => ?_
    fsteps_straight
    have hS1 := primalResColComp_stepVec (d := 2) hjLt3 (by omega) hnnzM hxjWsL hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hS0 hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj) hp1 hr1 ha1
    exact ih3a (k + 8, ()) _ (by dsimp only; rw [hk8]; omega)
      ⟨by omega, by omega, _, _,
        (show (k + 8 : BitVec 64).toNat = k.toNat + 4 + 4 by omega) ▸ hS1, fperm% hmA1⟩
  · have hkEq : k.toNat = n8 := by rw [hn8] at hkGe0; omega
    fsteps_straight
    refine wp_loop_inv_mu (ts := [i64])
      (fun (k, ()) m3b => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
        ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
      (fun (k, ()) => n4 - k.toNat)
      (fun J3b hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨by omega, by omega, rW, aW, hCol, hm3a⟩)
      (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
    clear hm3a; rcases hinv3b with ⟨hkLe2, hkMod4, rW2, aW2, hCol2, hm3b⟩
    have hrW2L := hCol2.1; have haW2L := hCol2.2.1; fguard => hkLt20 hkGe20
    · have hkLt : k.toNat < n4 := hn4 ▸ hkLt20
      have hk4 : (k + 4).toNat = k.toNat + 4 := bv64_add_toNat k 4 (by dsimp; omega)
      fsteps_straight
      refine wp_ld (ldV (d := 2) xjPtr k.toNat (a8 _ k) (fperm% hm3b) (by omega) hw) ?_
      fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
      refine wp_ld (ldV (d := 2) work2nPtr k.toNat (a8 _ k) (fperm% hm3b) (by omega) hw) ?_
      fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
      refine stV (d := 2) work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3b) (by omega) hw fun _ hmR0 => ?_
      fsteps_straight
      refine wp_ld (ldV (d := 2) aPtr k.toNat (a8 _ k) (fperm% hmR0) (by omega) hw) ?_
      fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
      refine stV (d := 2) aPtr k.toNat a0 (a8 _ k) (fperm% hmR0) (by omega) hw fun _ hmA0 => ?_
      fsteps_straight
      have hS0 := primalResColComp_stepVec (d := 2) hjLt3 (by omega) hnnzM hxjWsL hMy0 hMX0 hMβ0
        hMyBd hMXBd hMβBd hCol2 hxjGet hbF hgbj hxBd hbBd (lane_splatV4 bj) hp0 hr0 ha0
      exact ih3b (k + 4, ()) _ (by dsimp only; rw [hk4]; omega)
        ⟨by omega, by omega, _, _, hk4.symm ▸ hS0, fperm% hmA0⟩
    · fsteps_straight; exact hJtail k rW2 aW2 m3b (by omega) hCol2 hm3b

private theorem pu_col_tier3_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {M_y M_X M_β : Rat} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64} {Jtail : Cont [i64]}
    (H : ColTierHyp P β M_y M_X M_β j nnz n bj xjWs)
    (hCol0 : PrimalResColComp P β M_y M_X M_β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier3Sub work2nPtr n aPtr bj xjPtr (Jtail, ())) m3 := by
  rcases H with ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, hMy0, hMX0, hMβ0, hMyBd, hMXBd, hMβBd, hxjGet,
    hbF, hgbj, hxBd, hbBd⟩
  unfold puColTier3Sub; let n4 := P.n - P.n % 4
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColComp P β M_y M_X M_β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n4 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n4 := hn4 ▸ hkLt0
    obtain ⟨hk4, hk3, hkDec, hk4Le, hk4Mod⟩ := bv64_measure_sub4 hkLt hkMod4 hPnLt64
    fsteps_straight
    refine wp_ld (ldF xjPtr k.toNat (a8 _ k) (fperm% hm3a) (by omega)) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldF xjPtr (k.toNat + 1) (a8a _ k 1 (by omega)) (fperm% hm3a) (by omega)) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldF xjPtr (k.toNat + 2) (a8a _ k 2 (by omega)) (fperm% hm3a) (by omega)) ?_
    fsteps_straight; rename_i hp2; revert r hp2; intro p2 hp2
    refine wp_ld (ldF xjPtr (k.toNat + 3) (a8a _ k 3 (by omega)) (fperm% hm3a) (by omega)) ?_
    fsteps_straight; rename_i hp3; revert r hp3; intro p3 hp3
    refine wp_ld (ldF work2nPtr k.toNat (a8 _ k) (fperm% hm3a) (by omega)) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stF work2nPtr k.toNat r0 (a8 _ k) (fperm% hm3a) (by omega) fun _ hmr0 => ?_
    fsteps_straight
    refine wp_ld (ldF work2nPtr (k.toNat + 1) (a8a _ k 1 (by omega)) (fperm% hmr0)
      (by simp [hrWL]; omega)) ?_; fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stF work2nPtr (k.toNat + 1) r1 (a8a _ k 1 (by omega)) (fperm% hmr0)
      (by simp [hrWL]; omega) fun _ hmr1 => ?_; fsteps_straight
    refine wp_ld (ldF work2nPtr (k.toNat + 2) (a8a _ k 2 (by omega)) (fperm% hmr1)
      (by simp [hrWL]; omega)) ?_; fsteps_straight; rename_i hr2; revert r hr2; intro r2 hr2
    refine stF work2nPtr (k.toNat + 2) r2 (a8a _ k 2 (by omega)) (fperm% hmr1)
      (by simp [hrWL]; omega) fun _ hmr2 => ?_; fsteps_straight
    refine wp_ld (ldF work2nPtr (k.toNat + 3) (a8a _ k 3 (by omega)) (fperm% hmr2)
      (by simp [hrWL]; omega)) ?_; fsteps_straight; rename_i hr3; revert r hr3; intro r3 hr3
    refine stF work2nPtr (k.toNat + 3) r3 (a8a _ k 3 (by omega)) (fperm% hmr2)
      (by simp [hrWL]; omega) fun _ hmr3 => ?_; fsteps_straight
    refine wp_ld (ldF aPtr k.toNat (a8 _ k) (fperm% hmr3) (by omega)) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stF aPtr k.toNat a0 (a8 _ k) (fperm% hmr3) (by omega) fun _ hma0 => ?_; fsteps_straight
    refine wp_ld (ldF aPtr (k.toNat + 1) (a8a _ k 1 (by omega)) (fperm% hma0)
      (by simp [haWL]; omega)) ?_; fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stF aPtr (k.toNat + 1) a1 (a8a _ k 1 (by omega)) (fperm% hma0)
      (by simp [haWL]; omega) fun _ hma1 => ?_; fsteps_straight
    refine wp_ld (ldF aPtr (k.toNat + 2) (a8a _ k 2 (by omega)) (fperm% hma1)
      (by simp [haWL]; omega)) ?_; fsteps_straight; rename_i ha2; revert r ha2; intro a2 ha2
    refine stF aPtr (k.toNat + 2) a2 (a8a _ k 2 (by omega)) (fperm% hma1)
      (by simp [haWL]; omega) fun _ hma2 => ?_; fsteps_straight
    refine wp_ld (ldF aPtr (k.toNat + 3) (a8a _ k 3 (by omega)) (fperm% hma2)
      (by simp [haWL]; omega)) ?_; fsteps_straight; rename_i ha3; revert r ha3; intro a3 ha3
    refine stF aPtr (k.toNat + 3) a3 (a8a _ k 3 (by omega)) (fperm% hma2)
      (by simp [haWL]; omega) fun _ hma3 => ?_; fsteps_straight
    have h0 := hxjGet k.toNat (by omega); have h1 := hxjGet (k.toNat + 1) (by omega)
    have h2 := hxjGet (k.toNat + 2) (by omega); have h3 := hxjGet (k.toNat + 3) hk3
    have hStep4 := primalResColComp_step4_pk hjLt3 hk3 hnnzM hMy0 hMX0 hMβ0
      hMyBd hMXBd hMβBd hCol h0.1 h1.1 h2.1 h3.1 hbF h0.2 h1.2 h2.2 h3.2 hgbj hxBd hbBd
      hp0 hp1 hp2 hp3 rfl rfl rfl rfl rfl rfl rfl rfl hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
    exact ih3a (k + 4, ()) _ hkDec ⟨hk4Le, hk4Mod, _, _, hk4.symm ▸ hStep4, fperm% hma3⟩
  · fsteps_straight; exact hJtail k rW aW m3a (by omega) hCol hm3a

private theorem decodeLoBound_eq_some_some {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h; by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h

private theorem decodeHiBound_eq_some_some {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h; by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h

private theorem pu_res_comp_wp_cont {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hInitAll : PrimalResOuterComp P (fun c => f64ValRat (betaWs.getD c.val 0#64))
      Reg.M_y Reg.M_X Reg.M_β 0 0 rWs aWs)
    (hml : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml)
    (hRegK : ∀ (j3 r2_hi : BitVec 64) (rWs3 aWs3 : List (BitVec 64))
      (outJ : BwenCertOutStruct) (mJoin : Mem 64),
      rWs3.length = P.n → aWs3.length = P.n → f64IsFinite r2_hi = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      normSq (B.res β) ≤ f64ValRat r2_hi →
      f64ValRat r2_hi ≤ normSq (B.res β) +
        (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
        (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin →
      wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) mJoin) :
    wp Γ Q X (puResSub probPtr betaPtr work2nPtr outPtr ps.n ps.p aPtr) ml := by
  unfold puResSub
  have hRegH : PuRegWp Γ Q X probPtr betaPtr work2nPtr aPtr outPtr ps pb P loVal hiVal hlo hhi
      hcurv Reg betaWs R := hRegK
  clear hRegK; let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, hxL, _, _, _, _, _, _, _, hX, _, _, _, _⟩
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl; have hPnLt64 : P.n < 2 ^ 64 := by omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws
  let pHdr := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]
  let oHdr := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode]
  obtain ⟨R_l3, hRl3Def⟩ : ∃ R_l3 : Mem 64 → Prop,
      R_l3 = (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ grpMem ⋆
        oHdr ⋆ R) :=
    ⟨_, rfl⟩
  have hmL3 : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := by
    dsimp only [PuMem] at hml; rw [hRl3Def]; dsimp only [grpMem, pHdr, oHdr]; fperm hml
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 => ∃ rWs3 aWs3 : List (BitVec 64),
      PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat rWs3 aWs3 ∧
      (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
    (fun (j3, _, ()) => P.p - j3.toNat)
    (fun J3 hJ3 => by fsteps_straight; exact hJ3 _ _ ⟨rWs, aWs, hInitAll, hmL3⟩)
    (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  clear hmL3; rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
  have hjLe3 := hOut3.1; have hnnzLe3 := hOut3.2.1
  have hrL3 := hOut3.2.2.1; have haL3 := hOut3.2.2.2.1
  fguard => hjLt30 hjGe30
  · clear hRegH; have hjLt3 : j3.toNat < P.p := by omega
    fsteps_straight
    refine wp_ld (ldF betaPtr j3.toNat (a8 _ j3) (fperm% hm3) (by omega)) ?_
    fsteps_straight; apply wp_unroll_group; intro Jcol hJcol
    have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
        PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β (j3.toNat + 1) nnz'.toNat rWs' aWs' →
        (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' → Jcol (nnz', ()) m' := by
      intro nnz' rWs' aWs' m' hOutNext hmNext
      apply hJcol (nnz', ()) m'; fsteps_straight
      have hj1 : (j3 + 1#64).toNat = j3.toNat + 1 := bv64_add1_toNat j3 (by omega)
      exact ih3 (j3 + 1#64, nnz', ()) m' (by dsimp only; rw [hj1]; omega)
        ⟨rWs', aWs', hj1.symm ▸ hOutNext, hmNext⟩
    clear hJcol; fguard => _ hbjEq0
    · fsteps_straight
      have hmProb3 : (pHdr ⋆ _) m3 := fperm% hm3
      have hLdX : loadVal m3 i64 (probPtr + 24#64) = some ps.pX :=
        loadVal_array64 (i := 3) (by dsimp only [List.length]; decide) hmProb3
      refine wp_ld hLdX ?_; fsteps_straight
      have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 := bv64_add1_toNat nnz (by omega)
      have hnnzM : nnz.toNat + 1 ≤ bwenMaxDim := by omega
      let xjOff : Nat := j3.toNat * P.n
      have hxjMul : (j3 * ps.n).toNat = xjOff := by
        rw [BitVec.toNat_mul, hPn]
        have h1 := Nat.mul_le_mul (show j3.toNat ≤ 1048576 by omega) (show P.n ≤ 1048576 by omega)
        exact Nat.mod_eq_of_lt (by omega)
      have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j3 * ps.n) * 8#64 :=
        (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
      have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
        dsimp only [xjOff]
        have h1 : (j3.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
      obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
          xjWs = (pb.xWs.drop xjOff).take P.n := ⟨_, rfl⟩
      have hxjWsL : xjWs.length = P.n := by rw [hxjWsDef]; simp; omega
      obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
          Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
            array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
              (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
      have hSliceEq : array64 ps.pX pb.xWs =
          (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
        rw [hxjWsDef, hRxjDef, array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
      obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
          R_in = (pHdr ⋆ Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
      have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
          array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
        rw [hSliceEq] at hm3; rw [hRinDef]; fperm hm3
      clear hm3 hmProb3 hLdX
      generalize hxjPtrDef : ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
      have hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
          f64IsFinite (xjWs[idx]'(by omega)) = true ∧
          f64ValRat (xjWs[idx]'(by omega)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ := fun idx hi => by
        have hget : xjWs[idx]'(by omega) = pb.xWs.getD (xjOff + idx) 0#64 := by
          simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
          exact getElem_eq_getD pb.xWs 0#64 (by omega) rfl
        rw [hget]; exact hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩
      have hgb := getElem_eq_getD betaWs 0#64 (i := j3.toNat) (j := j3.toNat) (by omega) rfl
      have hbjF : f64IsFinite (betaWs[j3.toNat]'(by omega)) = true :=
        hgb.symm ▸ hBetaFin ⟨j3.toNat, hjLt3⟩
      have hgbj : f64ValRat (betaWs[j3.toNat]'(by omega)) = β ⟨j3.toNat, hjLt3⟩ := by rw [hgb]
      have hxBd : ∀ idx : Fin P.n, (P.X idx ⟨j3.toNat, hjLt3⟩).abs ≤ Reg.M_X :=
        fun idx => Reg.hX idx ⟨j3.toNat, hjLt3⟩
      have hbBd : (β ⟨j3.toNat, hjLt3⟩).abs ≤ Reg.M_β := by
        have ⟨hl, hh⟩ := hBoxFeas ⟨j3.toNat, hjLt3⟩; have ⟨hlB, hhB⟩ := Reg.hbox ⟨j3.toNat, hjLt3⟩
        rw [rat_abs_le_iff] at hlB hhB ⊢; grind
      apply wp_unroll_group; intro Jtail hJtail0
      have hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
          k.toNat ≤ P.n → PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat
            rW aW →
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
          Jtail (k, ()) m' := by
        intro k0 rW0 aW0 m0 hk0Le hCol0 hm0
        apply hJtail0 (k0, ()) m0; fsteps_straight
        refine wp_loop_inv_mu (ts := [i64])
          (fun (kt, ()) m3b => kt.toNat ≤ P.n ∧ ∃ rWt aWt : List (BitVec 64),
            PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat kt.toNat rWt aWt ∧
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m3b)
          (fun (kt, ()) => P.n - kt.toNat)
          (fun J3b hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hk0Le, rW0, aW0, hCol0, hm0⟩)
          (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
        clear hm0; rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
        have hrWtL := hColT.1; have haWtL := hColT.2.1; fguard => hktLt0 hktGe0
        · have hktLt : kt.toNat < P.n := hPn ▸ hktLt0
          obtain ⟨hkt1, hkt1Le, hktDec⟩ := bv64_measure_sub1 hktLt hPnLt64
          fsteps_straight
          refine wp_ld (ldF xjPtr kt.toNat (a8 _ kt) (fperm% hm3b) (by omega)) ?_
          fsteps_straight; rename_i hpk; revert r hpk; intro pk hpk
          refine wp_ld (ldF work2nPtr kt.toNat (a8 _ kt) (fperm% hm3b) (by omega)) ?_
          fsteps_straight; rename_i hrk; revert r hrk; intro rk hrk
          refine stF work2nPtr kt.toNat rk (a8 _ kt) (fperm% hm3b) (by omega) fun _ hmr => ?_
          fsteps_straight
          refine wp_ld (ldF aPtr kt.toNat (a8 _ kt) (fperm% hmr) (by omega)) ?_
          fsteps_straight; rename_i hak; revert r hak; intro ak hak
          refine stF aPtr kt.toNat ak (a8 _ kt) (fperm% hmr) (by omega) fun _ hma => ?_
          fsteps_straight
          rw [getElem_eq_getD rWt 0#64 (i := kt.toNat) (j := kt.toNat) (by omega) rfl] at hrk
          rw [getElem_eq_getD aWt 0#64 (i := kt.toNat) (j := kt.toNat) (by omega) rfl] at hak
          have hxk := hxjGet kt.toNat hktLt
          have hStep1 := primalResColComp_step1 hjLt3 hktLt hnnzM
            Reg.hMy Reg.hMX Reg.hMβ Reg.hNoOverflow.2.1 Reg.hNoOverflow.1 Reg.hNoOverflow.2.2.1
            hxk.1 hbjF hxk.2 hgbj (hxBd _) hbBd hColT hpk hrk hak
          exact ih3b (kt + 1, ()) _ hktDec ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1, fperm% hma⟩
        · fsteps_straight
          have hktEq : kt.toNat = P.n := by omega
          have hDone := primalResOuterComp_of_col_done hjLt3 hnnzLe3 (hktEq ▸ hColT)
          have hmBack : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
              array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
            rw [hSliceEq]; rw [hRinDef] at hm3b; fperm hm3b
          exact hJcolOk (nnz + 1#64) rWt aWt m3b (hnnz1.symm ▸ hDone) hmBack
      clear hJtail0
      have hCT : ColTierHyp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat ps.n
          (betaWs[j3.toNat]'(by omega)) xjWs :=
        ⟨hPn, hPnLt64, hjLt3, hnnzM, hxjWsL, Reg.hMy, Reg.hMX, Reg.hMβ, Reg.hNoOverflow.2.1,
          Reg.hNoOverflow.1, Reg.hNoOverflow.2.2.1, hxjGet, hbjF, hgbj, hxBd, hbBd⟩
      fguard => hn2560 _
      · fsplit_wp (pu_col_tier1_comp_wp hCT (primalResColComp_of_outer hOut3) hmIn0 hJtail)
      · fsteps_straight; apply wp_unroll_group; intro Jt2 hJt2
        have hJtail2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
            k.toNat ≤ P.n → PrimalResColComp P β Reg.M_y Reg.M_X Reg.M_β j3.toNat nnz.toNat k.toNat
              rW aW →
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
            Jt2 (k, ()) m' := fun k0 rW0 aW0 m0 hk0 hCol0 hm0 =>
          hJt2 (k0, ()) m0 <| by fsteps_straight; exact hJtail k0 rW0 aW0 m0 hk0 hCol0 hm0
        clear hJt2; fguard => hn1280 _
        · fsplit_wp (pu_col_tier2_comp_wp hCT (primalResColComp_of_outer hOut3) hmIn0 hJtail2)
        · fsplit_wp (pu_col_tier3_comp_wp hCT (primalResColComp_of_outer hOut3) hmIn0 hJtail2)
    · fsteps_straight
      have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
      have hgb := getElem_eq_getD betaWs 0#64 (i := j3.toNat) (j := j3.toNat) (by omega) rfl
      have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
        by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0; · exact h0
        · exfalso; have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
          rw [hgb] at hbjEq0; exact Bool.false_ne_true (hbjEq0.symm.trans h1)
      exact hJcolOk nnz rWs3 aWs3 m3 (primalResOuterComp_step_zero hjLt3 hOut3 hbj0) hm3
  · fsteps_straight
    have hj3Eq : j3.toNat = P.p := by omega
    have hOutFull : PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β P.p nnz.toNat rWs3 aWs3 := by
      rwa [hj3Eq] at hOut3
    have hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 := by
      rw [hRl3Def] at hm3; dsimp only [PuMem, grpMem, pHdr, oHdr] at hm3 ⊢; fperm hm3
    fsplit_wp (pu_fit_comp_wp_cont (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
      hVal0 hBoxFeas hOutFull hm4 fun r2_hi outJ mJoin hr2F hr2Lo hr2Ub hmJ =>
        hRegH j3 r2_hi rWs3 aWs3 outJ mJoin hrL3 haL3 hr2F hr2Lo hr2Ub hmJ)

/-- Shared residual + fit completeness WP for `bwen_primal_upper` parameterized by the regularizer
continuation `puRegSub` (reused verbatim by BOTH Tier-1 `P.ng = 0` and Tier-2 `P.ng > 0`!). -/
public theorem bwen_primal_upper_comp_wp_cont {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    {probPtr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    {Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem)
    (hVal : ValidatedProb ps pb P)
    (hbetaL : betaWs.length = P.p) (hw2nL : w2nWs.length = 2 * P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas
      (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hRegK : ∀ (j3 r2_hi : BitVec 64) (rWs3 aWs3 : List (BitVec 64))
      (outJ : BwenCertOutStruct) (mJoin : Mem 64),
      rWs3.length = P.n → aWs3.length = P.n → f64IsFinite r2_hi = true →
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      normSq (B.res β) ≤ f64ValRat r2_hi →
      f64ValRat r2_hi ≤ normSq (B.res β) +
        (P.n : Rat) * (16 * (P.n : Rat) + 64 * ((P.p : Rat) + 1)) * u64 * ratSq Reg.M_r +
        (P.n : Rat) * 96 * ((P.p : Rat) + 1) * (Reg.M_r + 1) * eta64 →
      PuMem probPtr betaPtr work2nPtr (work2nPtr + BitVec.ofNat 64 (8 * P.n)) outPtr ps pb
        betaWs rWs3 aWs3 outJ R mJoin →
      wp Γ Q X (puRegSub probPtr betaPtr outPtr j3 r2_hi) mJoin) :
    Func.wp Γ bwen_primal_upper_body (probPtr, betaPtr, work2nPtr, outPtr, ()) mem Q X := by
  unfold Func.wp bwen_primal_upper_body
  have hRegH : PuRegWp Γ Q X probPtr betaPtr work2nPtr (work2nPtr + BitVec.ofNat 64 (8 * P.n))
      outPtr ps pb P loVal hiVal hlo hhi hcurv Reg betaWs R := hRegK
  clear hRegK; let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hVal0 := hVal
  rcases hVal with ⟨hPn, hPp, _, _, _, _, _, _, _, _, _, _, hyL, _, _, _, hloL, hhiL, _, _, hY, hC,
    _, _⟩
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  let rWs0 : List (BitVec 64) := w2nWs.take P.n; let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le (by omega)
  have haWs0L : aWs0.length = P.n := by simp [aWs0, hw2nL]; omega
  let grpMem : Mem 64 → Prop :=
    if ps.nGroups = 0#64 then emp
    else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
      array64 ps.pGroupW pb.gWws
  have hmUnf0 : PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := by
    unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
    rw [array64_split_at work2nPtr w2nWs P.n (by omega),
      (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
    dsimp only [PuMem, rWs0, aWs0]; fperm hm
  clear hm; dsimp only [PuMem] at hmUnf0
  let pHdr := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]
  let oHdr := array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
    out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode]
  have hmProb : (pHdr ⋆ _) mem := fperm% hmUnf0
  have hLdN : loadVal mem i64 probPtr = some ps.n := by
    simpa [BitVec.add_zero] using
      loadVal_array64 (i := 0) (by dsimp only [List.length]; decide) hmProb
  have hLdP : loadVal mem i64 (probPtr + 8#64) = some ps.p :=
    loadVal_array64 (i := 1) (by dsimp only [List.length]; decide) hmProb
  have hLdLo : loadVal mem i64 (probPtr + 64#64) = some ps.pLo :=
    loadVal_array64 (i := 8) (by dsimp only [List.length]; decide) hmProb
  have hLdHi : loadVal mem i64 (probPtr + 72#64) = some ps.pHi :=
    loadVal_array64 (i := 9) (by dsimp only [List.length]; decide) hmProb
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight; refine wp_ld hLdP ?_; fsteps_straight
  generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
  have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
    (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
  have hmUnf := hmUnf0; clear hmUnf0
  refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j.toNat ≤ P.p)
    (fun (j, ()) => P.p - j.toNat)
    (fun Jb hJb => by fsteps_straight; exact hJb _ (Nat.zero_le _))
    (fun Jb (j, ()) hjLe ihB => ?_)
  fguard => hjLt0 hjGe0
  · have hjLt : j.toNat < P.p := by omega
    let cF : Fin P.p := ⟨j.toNat, hjLt⟩
    have hgb := getElem_eq_getD betaWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
    have hglo := getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
    have hghi := getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
    have hbf : f64IsFinite (betaWs[j.toNat]'(by omega)) = true := hgb.symm ▸ hBetaFin cF
    have hCj := hC cF
    have hloDec := hCj.2.2.2.2.2.2.1; rw [hlo cF] at hloDec
    have hhiDec := hCj.2.2.2.2.2.2.2; rw [hhi cF] at hhiDec
    obtain ⟨hloF, hloV⟩ := decodeLoBound_eq_some_some hloDec
    obtain ⟨hhiF, hhiV⟩ := decodeHiBound_eq_some_some hhiDec
    have hleLo : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega))
        (betaWs[j.toNat]'(by omega)) = true := by
      rw [hglo, hgb, fcmpLeaf_eq_rat_le hloF (hBetaFin cF), hloV]; exact (hBoxFeas cF).1
    have hleHi : fcmpLeaf .le .d (betaWs[j.toNat]'(by omega))
        (pb.hiWs[j.toNat]'(by omega)) = true := by
      rw [hgb, hghi, fcmpLeaf_eq_rat_le (hBetaFin cF) hhiF, hhiV]; exact (hBoxFeas cF).2
    fsteps_straight
    refine wp_ld (ldF betaPtr j.toNat (a8 _ j) (fperm% hmUnf) (by omega)) ?_
    fsteps_straight; apply wp_unroll_group; intro _ _
    fguard => _ hbfNF
    rotate_left 1
    · exact False.elim (not_iv_is_finite_false hbf hbfNF)
    fsteps_straight; refine wp_ld hLdLo ?_; fsteps_straight
    refine wp_ld (ldF ps.pLo j.toNat (a8 _ j) (fperm% hmUnf) (by omega)) ?_
    fguard => _ hloGt
    rotate_left 1
    · rw [hleLo] at hloGt; cases hloGt
    fsteps_straight; refine wp_ld hLdHi ?_; fsteps_straight
    refine wp_ld (ldF ps.pHi j.toNat (a8 _ j) (fperm% hmUnf) (by omega)) ?_
    fguard => _ hhiGt
    rotate_left 1
    · rw [hleHi] at hhiGt; cases hhiGt
    fsteps_straight; have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
    exact ihB (j + 1#64, ()) (by dsimp only; rw [hj1]; omega) (by dsimp only; rw [hj1]; omega)
  · fsteps_straight
    obtain ⟨R_l2, hRl2Def⟩ : ∃ R_l2 : Mem 64 → Prop,
        R_l2 = (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          grpMem ⋆ array64 betaPtr betaWs ⋆ oHdr ⋆ R) := ⟨_, rfl⟩
    have hmL2 : (pHdr ⋆ array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆
        array64 aPtr aWs0 ⋆ R_l2) mem := by
      rw [hRl2Def]; dsimp only [grpMem, pHdr, oHdr]; fperm hmUnf
    clear hmUnf hmProb hLdN hLdP hLdLo hLdHi
    refine wp_loop_inv_mu (ts := [i64])
      (fun (i, ()) ml => i.toNat ≤ P.n ∧ ∃ rWs aWs : List (BitVec 64),
        rWs.length = P.n ∧ aWs.length = P.n ∧
        (pHdr ⋆ array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆
          array64 aPtr aWs ⋆ R_l2) ml ∧
        ∀ k : Fin P.n, k.val < i.toNat →
          rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
          aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
      (fun (i, ()) => P.n - i.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        exact hJ2 _ _ ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmL2, fun _ h => by simp at h⟩)
      (fun J2 (i, ()) ml hinv2 ih2 => ?_)
    clear hmL2; rcases hinv2 with ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩; fguard => hiLt0 hiGe0
    · have hiLt : i.toNat < P.n := by omega
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
      fsteps_straight
      have hmProbL : (pHdr ⋆ _) ml := fperm% hml
      have hLdY : loadVal ml i64 (probPtr + 32#64) = some ps.pY :=
        loadVal_array64 (i := 4) (by dsimp only [List.length]; decide) hmProbL
      refine wp_ld hLdY ?_; fsteps_straight
      refine wp_ld (ldF ps.pY i.toNat (a8 _ i) (fperm% hml) (by omega)) ?_; fsteps_straight
      refine stF work2nPtr i.toNat (pb.yWs[i.toNat]'(by omega)) (a8 _ i) (fperm% hml) (by omega)
        fun _ hmr => ?_; fsteps_straight
      refine stF aPtr i.toNat ((pb.yWs[i.toNat]'(by omega)) &&& ivAbsMask) (a8 _ i) (fperm% hmr)
        (by omega) fun _ hma => ?_; fsteps_straight
      refine ih2 (i + 1#64, ()) _ (by dsimp only; rw [hi1]; omega)
        ⟨by rw [hi1]; omega, _, _, by simp [hrL], by simp [haL], fperm% hma, fun k hk => ?_⟩
      rw [hi1] at hk
      by_cases hki : k.val = i.toNat
      · rw [hki, getD_set_self rWs i.toNat _ 0#64 (by omega),
          getD_set_self aWs i.toNat _ 0#64 (by omega), getElem_eq_getD pb.yWs 0#64 (by omega) rfl]
        exact ⟨rfl, rfl⟩
      · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki, getD_set_ne aWs i.toNat k.val _ 0#64 hki]
        exact hinit k (by omega)
    · fsteps_straight
      have hInitAll : PrimalResOuterComp P β Reg.M_y Reg.M_X Reg.M_β 0 0 rWs aWs :=
        primalResOuterComp_of_init hrL haL hY Reg.hy (fun k => hinit k (by omega))
      have hmlP : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml := by
        rw [hRl2Def] at hml; dsimp only [PuMem, grpMem, pHdr, oHdr] at hml ⊢; fperm hml
      fsplit_wp (pu_res_comp_wp_cont (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
        hVal0 hbetaL hBetaFin hBoxFeas hInitAll hmlP
        fun j3 r2_hi rWs3 aWs3 outJ mJoin hr3 ha3 hr2F hr2Lo hr2Ub hmJ =>
          hRegH j3 r2_hi rWs3 aWs3 outJ mJoin hr3 ha3 hr2F hr2Lo hr2Ub (haPtrEq.symm ▸ hmJ))

#assert_std3 bwen_primal_upper_comp_wp_cont

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperCompSpec` on Tier-1 finite-box problems
(`<= std3`, zero `sorry`). -/
public theorem bwen_primal_upper_comp_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec) :
    ∀ xs m Q X, bwenPrimalUpperCompSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, betaWs, w2nWs, out0, R,
      hm, hVal, hNg0, hbetaL, hw2nL, hBetaFin, hBoxFeas, hQ⟩
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  have hPBoxFeas : P.BoxFeas β :=
    (P.toBwenProblem_boxFeas_iff loVal hiVal hlo hhi hcurv β).mp hBoxFeas
  exact bwen_primal_upper_comp_wp_cont (Reg := Reg) hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
    hm hVal hbetaL hw2nL hBetaFin hBoxFeas fun j3 r2_hi rWs3 aWs3 outJ mJoin hr3 ha3 hr2F hr2Lo
      hr2Ub hmJ =>
    pu_reg_comp_wp (Reg := Reg) hAddHi hMulHi hVal hNg0 hbetaL hr3 ha3 hBetaFin hBoxFeas hr2F
      hr2Lo hr2Ub hmJ fun rWs aWs pHi m' hrL haL hm' ⟨hpF, hLo, hUb⟩ => by
        have hNorm : ∃ sβ : Fin P.effNg →
            Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi := by
          let sβ : Fin P.effNg → Rat :=
            fun g => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
          have hNB : P.NormBounds β sβ := fun g => by
            have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
              (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
            dsimp only [sβ]
            let a := rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))
            have ha2 : 0 ≤ a * a := Rat.mul_nonneg hnn hnn
            exact ⟨by grind, by change a ≤ ratSq (a + 1); unfold ratSq; grind⟩
          have hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 := fun g =>
            Or.inl ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNg0).2.2 g).1
          have hEq := P.toBwenProblem_obj_eq loVal hiVal hlo hhi hcurv hbwen β sβ
          exact ⟨sβ, hNB, hEq ▸ hLo⟩
        refine hQ (rWs ++ aWs) { outJ with P_hi := pHi } m' (by simp [hrL, haL]; omega) ?_
          hpF hPBoxFeas hNorm hLo hUb
        unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
        dsimp only [PuMem] at hm'; rw [array64_append work2nPtr rWs aWs, hrL]; fperm hm'

#assert_std3 bwen_primal_upper_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalComp
