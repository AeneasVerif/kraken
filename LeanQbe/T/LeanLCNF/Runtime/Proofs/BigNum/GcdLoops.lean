/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.GcdMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Modular Sub-Expression WP Proofs for Iterative 63-bit Lehmer `bn_nat_gcd` (`GcdLoops`)

Extracts and proves the 5 core sub-expressions of `bn_nat_gcd_body`:
- `gcdNb1_wp`: `nb == 1` branch (`na == 1` load vs `bn_divmod` + binary Stein `gcd_11`)
- `gcdExtract_wp`: top-63-bit extraction (`c0_clz64` + double-limb shifts)
- `gcdLehmerInner_wp`: 63-bit `while (true)` Lehmer cofactor loop (`even`/`!even`)
- `gcdLincombPair_wp`: cofactor linear-combination loops into `t0` & `t1` + `bn_trim` + pointer swap
- `gcdWhileLoop_wp`: outer `while (nb > 0)` loop with permutation-invariant 4-buffer tracking
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.BvBits
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Pure-Step Helpers & Buffer-Permutation Invariant -/

private theorem bv64_0_eq : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_1_eq : (1 : BitVec 64) = 1#64 := rfl
private theorem bv64_2_eq : (2 : BitVec 64) = 2#64 := rfl
private theorem bv64_8_eq : (8 : BitVec 64) = 8#64 := rfl
private theorem bv64_64_eq : (64 : BitVec 64) = 64#64 := rfl

private theorem wp_let_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (args : Tup (Arg Val) [.bits 32]) (k : Tup Val [.bits 64] → Expr Val Cont rs) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) args) k) m =
      wp Γ Q X (k (args.1.val.signExtend 64, ())) m :=
  wp_let_sext_eq 32 64 args k

private theorem sext32_64_1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl

local macro "step_pure" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_lshr_eq,
      LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_cmp_eq,
      LeanQbe.T.wp_let_clz_eq, LeanQbe.T.wp_let_ctz_eq,
      LeanQbe.T.wp_let_umulw_eq, wp_let_addc_p2, wp_let_subb_p2, wp_let_sext32_64,
      LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there,
      bv64_0_eq, bv64_1_eq, bv64_2_eq, bv64_8_eq, bv64_64_eq, sext32_64_1,
      cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

local macro "step_jump" : tactic =>
  `(tactic| simp only [LeanQbe.T.wp_jump, LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
    LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
    bv64_0_eq, bv64_1_eq, bv64_2_eq, bv64_8_eq, bv64_64_eq])

private theorem bv64_mul8_sub {x : BitVec 64} {c : Nat} (hle : c ≤ x.toNat) :
    (x - BitVec.ofNat 64 c) * 8#64 = BitVec.ofNat 64 (8 * (x.toNat - c)) := by
  rw [bv64_sub_ofNat hle, bv64_mul8_ofNat_eq]

private theorem wp_ternary_bool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cond : Bool} {vt vf : BitVec 64} {body : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (body (if cond then vt else vf, ())) m) :
    wp Γ Q X (.group (fun _ => Blocks.cons body Blocks.nil)
      (fun Js => .jnz (Arg.var cond) (.jump Js.1 (Arg.var vt, ()))
        (.jump Js.1 (Arg.var vf, ())))) m := by
  refine LeanQbe.T.wp_join_group
    (fun (y : Tup Val [i64]) m' => m' = m ∧ y.1 = if cond then vt else vf)
    ?_ ?_
  · intro _ ⟨v, ⟨⟩⟩ m' ⟨hm', hv⟩
    subst m'; dsimp only at hv; subst v
    rw [Blocks.get_here]; exact h
  · intro J hJ
    cases cond
    · refine wp_jnz_false rfl ?_; step_jump; exact hJ (vf, ()) m ⟨rfl, rfl⟩
    · refine wp_jnz_true rfl ?_; step_jump; exact hJ (vt, ()) m ⟨rfl, rfl⟩

private theorem gcd_sep3_pull1 (A B R : Mem 64 → Prop) : (A ⋆ B ⋆ R) = (A ⋆ (B ⋆ R)) := by ac_rfl
private theorem gcd_sep3_pull2 (A B R : Mem 64 → Prop) : (A ⋆ B ⋆ R) = (B ⋆ (A ⋆ R)) := by ac_rfl
private theorem gcd_sep_pull1 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (A ⋆ (B ⋆ C ⋆ D ⋆ R)) := by ac_rfl
private theorem gcd_sep_pull2 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (B ⋆ (A ⋆ C ⋆ D ⋆ R)) := by ac_rfl
private theorem gcd_sep_pull3 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (C ⋆ (A ⋆ B ⋆ D ⋆ R)) := by ac_rfl
private theorem gcd_sep_pull4 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (D ⋆ (A ⋆ B ⋆ C ⋆ R)) := by ac_rfl
private theorem gcd_sep_pair12 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (A ⋆ B ⋆ (C ⋆ D ⋆ R)) := by ac_rfl
private theorem gcd_sep_swap12 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (B ⋆ A ⋆ C ⋆ D ⋆ R) := by ac_rfl
private theorem gcd_sep_cycle2431 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (B ⋆ D ⋆ C ⋆ A ⋆ R) := by ac_rfl
private theorem gcd_sep_swap_uv_t0t1 (A B C D R : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ R) = (C ⋆ D ⋆ A ⋆ B ⋆ R) := by ac_rfl
private theorem gcd_sep_rot21_34 (A B C D R : Mem 64 → Prop) :
    (B ⋆ A ⋆ C ⋆ D ⋆ R) = (C ⋆ D ⋆ A ⋆ B ⋆ R) := by ac_rfl

private theorem gcd_lt_of_le_eq {x n l : Nat} (hl : l = n) (hx : x < n) : x < l :=
  hl.symm ▸ hx
private theorem gcd_lt_of_eq {x n l : Nat} (hl : l = n) (hx : x < n) : x < l := hl.symm ▸ hx
private theorem gcd_sub1_lt {n l : Nat} (hpos : 1 ≤ n) (hle : n ≤ l) : n - 1 < l := by omega
private theorem gcd_sub2_lt {n l : Nat} (hpos : 2 ≤ n) (hle : n ≤ l) : n - 2 < l := by omega
private theorem gcd_sub1_le {n : Nat} (hpos : 1 ≤ n) : 1 ≤ n := hpos
private theorem gcd_sub2_le {n : Nat} (hpos : 2 ≤ n) : 2 ≤ n := hpos
private theorem gcd_ge2_to_ge1 {n : Nat} (h : 2 ≤ n) : 1 ≤ n := by omega
private theorem gcd_lt64_of_le {x n : Nat} (hle : x ≤ n) (hn : n < 2 ^ 64) : x < 2 ^ 64 := by omega

/-- Permutation-invariant reassembly witness for the 4 equal-sized `maxn`-limb scratch buffers
`(u, v, t0, t1)` inside `scr[0 .. 4*maxn)`. Every pointer swap preserves `GcdBufPerm` in 1 line. -/
@[expose] public def GcdBufPerm (scr : BitVec 64) (maxn : Nat) (u v t0 t1 : BitVec 64) : Prop :=
  ∀ (sU sV sT0 sT1 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64),
    sU.length = maxn → sV.length = maxn → sT0.length = maxn → sT1.length = maxn →
    (array64 u sU ⋆ array64 v sV ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R) m →
    ∃ scr4 : List (BitVec 64), scr4.length = 4 * maxn ∧ (array64 scr scr4 ⋆ R) m

public theorem GcdBufPerm.base (scr : BitVec 64) (maxn : Nat) :
    GcdBufPerm scr maxn scr
      (scr + BitVec.ofNat 64 (8 * maxn))
      (scr + BitVec.ofNat 64 (8 * (maxn + maxn)))
      (scr + BitVec.ofNat 64 (8 * (maxn + maxn + maxn))) := by
  intro s0 s1 s2 s3 R m h0 h1 h2 h3 hm
  refine ⟨s0 ++ s1 ++ s2 ++ s3, by simp [h0, h1, h2, h3]; omega, ?_⟩
  have hjoin := array64_join4 scr s0 s1 s2 s3 maxn maxn maxn h0 h1 h2
  rw [← hjoin]
  exact hm

public theorem GcdBufPerm.swap_uv {scr u v t0 t1 : BitVec 64} {maxn : Nat}
    (h : GcdBufPerm scr maxn u v t0 t1) : GcdBufPerm scr maxn v u t0 t1 :=
  fun sV sU sT0 sT1 R m hV hU h0 h1 hm =>
    h sU sV sT0 sT1 R m hU hV h0 h1 (sep_cast hm (gcd_sep_swap12 _ _ _ _ _))

private theorem GcdBufPerm.cycle_uvt1 {scr u v t0 t1 : BitVec 64} {maxn : Nat}
    (h : GcdBufPerm scr maxn u v t0 t1) : GcdBufPerm scr maxn v t1 t0 u :=
  fun sV sT1 sT0 sU R m hV h1 h0 hU hm =>
    h sU sV sT0 sT1 R m hU hV h0 h1 (sep_cast hm (gcd_sep_cycle2431 _ _ _ _ _).symm)

private theorem GcdBufPerm.swap_uv_t0t1 {scr u v t0 t1 : BitVec 64} {maxn : Nat}
    (h : GcdBufPerm scr maxn u v t0 t1) : GcdBufPerm scr maxn t0 t1 u v :=
  fun sT0 sT1 sU sV R m h0 h1 hU hV hm =>
    h sU sV sT0 sT1 R m hU hV h0 h1 (sep_cast hm (gcd_sep_swap_uv_t0t1 _ _ _ _ _))

/-! ## 2. Sub-Expression Extractions from `bn_nat_gcd_body` -/

c0_subexpr! gcdWhileLoopExpr from bn_nat_gcd_body at
  [ callSkip 1, callSkip 1
  , group, entry, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, callSkip 1, letSkip 6
  , callSkip 1, callSkip 1
  , group, body 0
  , group, entry ]

private c0_subexpr! gcdNb1Expr from bn_nat_gcd_body at
  [ callSkip 1, callSkip 1
  , group, entry, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, callSkip 1, letSkip 6
  , callSkip 1, callSkip 1
  , group, body 0
  , group, entry
  , group, body 0, letSkip 1, jnzT, letSkip 1, jnzT ]

private c0_subexpr! gcdExtractExpr from bn_nat_gcd_body at
  [ callSkip 1, callSkip 1
  , group, entry, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, callSkip 1, letSkip 6
  , callSkip 1, callSkip 1
  , group, body 0
  , group, entry
  , group, body 0, letSkip 1, jnzT, letSkip 1, jnzF
  , letSkip 3, loadSkip 1, letSkip 1
  , group, entry ]

private c0_subexpr! gcdLehmerInnerExpr from bn_nat_gcd_body at
  [ callSkip 1, callSkip 1
  , group, entry, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, callSkip 1, letSkip 6
  , callSkip 1, callSkip 1
  , group, body 0
  , group, entry
  , group, body 0, letSkip 1, jnzT, letSkip 1, jnzF
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , letSkip 4
  , group, entry ]

private c0_subexpr! gcdLincombPairExpr from bn_nat_gcd_body at
  [ callSkip 1, callSkip 1
  , group, entry, letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, jnzF, letSkip 1, jnzF
  , group, body 0
  , letSkip 1, callSkip 1, letSkip 6
  , callSkip 1, callSkip 1
  , group, body 0
  , group, entry
  , group, body 0, letSkip 1, jnzT, letSkip 1, jnzF
  , letSkip 3, loadSkip 1, letSkip 1
  , group, body 0
  , letSkip 4
  , group, body 0
  , group, entry, letSkip 1, jnzF
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0
  , group, body 0 ]

/-! ## 3. Single-Limb Branch (`nb == 1`) with Binary Stein `gcd_11` (`gcdNb1_wp`) -/

private theorem gcdNb1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    {Js : Tup Cont [[i64, i64, i64, i64, i64, i64]]}
    {na nb u v t0 t1 : BitVec 64} {maxn aCur bCur : Nat}
    {sU sV sT0 sT1 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnaPos : 0 < na.toNat) (hnaLe : na.toNat ≤ maxn)
    (hmaxPos : 0 < maxn)
    (hsU : sU.length = maxn) (hsV : sV.length = maxn)
    (hsT0 : sT0.length = maxn) (hsT1 : sT1.length = maxn)
    (haVal : limbsVal (sU.take na.toNat) = aCur)
    (hbVal : limbsVal (sV.take 1) = bCur)
    (hbPos : 0 < bCur)
    (hm : (array64 u sU ⋆ array64 v sV ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R) m)
    (hBreak : ∀ (sU' sT0' sT1' : List (BitVec 64)) (m' : Mem 64),
      sU'.length = maxn → sT0'.length = maxn → sT1'.length = maxn →
      limbsVal (sU'.take 1) = Nat.gcd aCur bCur →
      (array64 u sU' ⋆ array64 v sV ⋆ array64 t0 sT0' ⋆ array64 t1 sT1' ⋆ R) m' →
      Js.1 (1#64, nb, u, v, t0, t1, ()) m') :
    wp Γ Q X (gcdNb1Expr Js na nb u v t0 t1) m := by
  have hTake1 : ∀ {xs : List (BitVec 64)} (h : 0 < xs.length), limbsVal (xs.take 1) = xs[0].toNat :=
    fun {xs} h => by simp [list_take_succ_append h]
  have hgvVal : (sV[0]'(by omega)).toNat = bCur := by
    rw [← hTake1 (by omega), hbVal]
  have hgvNe0 : sV[0]'(by omega) ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hgvVal] at this; simp at this; omega
  unfold gcdNb1Expr
  step_pure
  refine wp_load_array64 (base := v) (xs := sV)
    (R := array64 u sU ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R)
    (i := 0) (by simp [Arg.val]) (hsV ▸ hmaxPos) (sep_cast hm (gcd_sep_pull2 _ _ _ _ _)) ?_
  let gv0 := sV[0]'(by omega)
  -- Join group for `gu` (`if (na == 1) gu = u[0] else { bn_divmod; gu = t1[0] }`)
  refine LeanQbe.T.wp_join_group
    (fun (p : Tup Val [i64]) m1 =>
      ∃ sT0' sT1', sT0'.length = maxn ∧ sT1'.length = maxn ∧
        Nat.gcd gv0.toNat p.1.toNat = Nat.gcd aCur bCur ∧
        (array64 u sU ⋆ array64 v sV ⋆ array64 t0 sT0' ⋆ array64 t1 sT1' ⋆ R) m1)
    ?_ ?_
  · intro _ ⟨gu0, ⟨⟩⟩ m1 ⟨sT0', sT1', hsT0', hsT1', hgcdGu, hm1⟩
    simp only [Blocks.get_here]; dsimp only at hgcdGu
    -- Join group for `if (gu != 0) { Stein gcd_11 }` -> `(gvFin, guFin)`
    refine LeanQbe.T.wp_join_group
      (fun (p : Tup Val [i64, i64]) m2 =>
        m2 = m1 ∧ p.1.toNat = Nat.gcd aCur bCur)
      ?_ ?_
    · intro _ ⟨gvFin, _, ⟨⟩⟩ m2 ⟨hm2, hgvFin⟩
      subst m2; simp only [Blocks.get_here]; dsimp only at hgvFin
      step_pure
      refine wp_store_array64 (base := u) (xs := sU)
        (R := array64 v sV ⋆ array64 t0 sT0' ⋆ array64 t1 sT1' ⋆ R)
        (i := 0) (by simp [Arg.val]) (by omega) (sep_cast hm1 (by ac_rfl)) ?_
      intro m3 hm3
      step_jump
      refine hBreak (sU.set 0 gvFin) sT0' sT1' m3 (by simp [hsU]) hsT0' hsT1' ?_
        (sep_cast hm3 (by ac_rfl))
      rw [hTake1 (by simp [hsU]; omega), List.getElem_set_self]
      exact hgvFin
    · intro Jst hJst
      step_pure
      by_cases hgu0 : gu0 = 0#64
      · have hneF : (gu0 != 0#64) = false := by simp [hgu0]
        refine wp_jnz_false hneF ?_
        step_jump; apply hJst
        refine ⟨rfl, ?_⟩
        dsimp only; rw [← hgcdGu, hgu0]; simp [gv0]
      · have hneT : (gu0 != 0#64) = true := bne_iff_ne.mpr hgu0
        refine wp_jnz_true hneT ?_
        step_pure
        have hctzV := ctz64_spec hgvNe0; dsimp only at hctzV
        have hctzU := ctz64_spec hgu0; dsimp only at hctzU
        let sa := gv0.reverse.clz
        let sb := gu0.reverse.clz
        -- Join group for `shift = (sa < sb) ? sa : sb`
        refine LeanQbe.T.wp_join_group
          (fun (p : Tup Val [i64]) m2 => m2 = m1 ∧ p.1.toNat = min sa.toNat sb.toNat)
          ?_ ?_
        · intro _ ⟨sh, ⟨⟩⟩ m2 ⟨hm2, hshEq⟩
          subst m2; simp only [Blocks.get_here]; dsimp only at hshEq
          step_pure
          -- Binary Stein loop `while (gv != gu)`
          refine wp_loop_inv
            (fun (p : Tup Val [i64, i64]) mL =>
              mL = m1 ∧ p.1.toNat % 2 = 1 ∧ p.2.1.toNat % 2 = 1 ∧
              Nat.gcd p.1.toNat p.2.1.toNat =
                Nat.gcd (gv0 >>> sa.toNat).toNat (gu0 >>> sb.toNat).toNat)
            (fun (p : Tup Val [i64, i64]) _ => p.1.toNat + p.2.1.toNat)
            (fun Jlp hJlp => by
              step_jump; apply hJlp
              have hsaM : sa.toNat % 64 = sa.toNat := Nat.mod_eq_of_lt hctzV.1
              have hsbM : sb.toNat % 64 = sb.toNat := Nat.mod_eq_of_lt hctzU.1
              refine ⟨rfl, ?_, ?_, ?_⟩
              · dsimp only; rw [hsaM]; exact hctzV.2.2.1
              · dsimp only; rw [hsbM]; exact hctzU.2.2.1
              · dsimp only; rw [hsaM, hsbM])
            ?_
          intro Jlp ⟨gv, gu, ⟨⟩⟩ mL ⟨hmL, hgvOdd, hguOdd, hgcdInv⟩ hRec
          subst mL; dsimp only at hgvOdd hguOdd hgcdInv
          step_pure
          by_cases heq : gv = gu
          · have hneF : (gv != gu) = false := by simp [heq]
            refine wp_jnz_false hneF ?_
            step_pure; step_jump; apply hJst
            have hfin := nat_gcd_stein_finish hgvNe0 hgu0 (g := gv)
              (by rw [← hgcdInv, heq, Nat.gcd_self])
            dsimp only at hfin
            refine ⟨rfl, ?_⟩
            dsimp only
            rw [hshEq, Nat.mod_eq_of_lt hfin.1, hfin.2, hgcdGu]
          · have hneT : (gv != gu) = true := bne_iff_ne.mpr heq
            refine wp_jnz_true hneT ?_
            -- Join group for `if (gv < gu) swap(gv, gu)`
            refine LeanQbe.T.wp_join_group
              (fun (p : Tup Val [i64, i64]) mS =>
                mS = m1 ∧ p.2.1.toNat < p.1.toNat ∧
                p.1.toNat % 2 = 1 ∧ p.2.1.toNat % 2 = 1 ∧
                p.1.toNat + p.2.1.toNat = gv.toNat + gu.toNat ∧
                Nat.gcd p.1.toNat p.2.1.toNat =
                  Nat.gcd (gv0 >>> sa.toNat).toNat (gu0 >>> sb.toNat).toNat)
              ?_ ?_
            · intro _ ⟨gv1, gu1, ⟨⟩⟩ mS ⟨hmS, hgt1, hgv1Odd, hgu1Odd, hsum1, hgcd1⟩
              subst mS; simp only [Blocks.get_here]
              dsimp only at hgt1 hgv1Odd hgu1Odd hsum1 hgcd1
              step_pure; step_jump
              have hstep := nat_gcd_stein_step hgu1Odd hgt1
              dsimp only at hstep
              have hctzD := ctz64_spec hstep.1; dsimp only at hctzD
              have hdM : (gv1 - gu1).reverse.clz.toNat % 64 = (gv1 - gu1).reverse.clz.toNat :=
                Nat.mod_eq_of_lt hctzD.1
              apply hRec
              · dsimp only; rw [hdM]; have := hstep.2.2.1; omega
              · refine ⟨rfl, ?_, hgu1Odd, ?_⟩
                · dsimp only; rw [hdM]; exact hstep.2.1
                · dsimp only; rw [hdM, hstep.2.2.2, hgcd1]
            · intro Jsw hJsw
              step_pure
              by_cases hlt : gv.toNat < gu.toNat
              · have hltT : gv.ult gu = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hlt
                refine wp_jnz_true hltT ?_; step_jump; apply hJsw
                refine ⟨rfl, hlt, hguOdd, hgvOdd, Nat.add_comm _ _, ?_⟩
                rw [Nat.gcd_comm]; exact hgcdInv
              · have hltF : gv.ult gu = false := by
                  rw [BitVec.ult, decide_eq_false_iff_not]; exact hlt
                have hneNat : gv.toNat ≠ gu.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
                refine wp_jnz_false hltF ?_; step_jump; apply hJsw
                exact ⟨rfl, by dsimp only; omega, hgvOdd, hguOdd, rfl, hgcdInv⟩
        · intro Jsh hJsh
          step_pure
          by_cases hlt : sa.toNat < sb.toNat
          · have hltT : sa.ult sb = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hlt
            refine wp_jnz_true hltT ?_; step_jump; apply hJsh
            exact ⟨rfl, by dsimp only [sa, sb, gv0] at hlt ⊢; omega⟩
          · have hltF : sa.ult sb = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact hlt
            refine wp_jnz_false hltF ?_; step_jump; apply hJsh
            exact ⟨rfl, by dsimp only [sa, sb, gv0] at hlt ⊢; omega⟩
  · intro Jgu hJgu
    step_pure
    by_cases hna1 : na.toNat = 1
    · have hna1T : (na == 1#64) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hna1]
      refine wp_jnz_true hna1T ?_
      step_pure
      refine wp_load_array64 (base := u) (xs := sU)
        (R := array64 v sV ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R)
        (i := 0) (by simp [Arg.val]) (hsU ▸ hmaxPos)
        (sep_cast hm (gcd_sep_pull1 _ _ _ _ _)) ?_
      step_jump; apply hJgu
      refine ⟨sT0, sT1, hsT0, hsT1, ?_, hm⟩
      dsimp only
      have hu0 : (sU[0]'(by omega)).toNat = aCur := by
        rw [← hTake1 (by omega), ← hna1, haVal]
      rw [hgvVal, hu0, Nat.gcd_comm]
    · have hna1F : (na == 1#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hna1; rw [h]; decide
      refine wp_jnz_false hna1F ?_
      have hvLast : sV[(1#64 : BitVec 64).toNat - 1]! ≠ 0#64 := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < sV.length),
          hgvNe0]
      apply bn_divmod_call_wp Γ hDivMod (nb := 1#64)
        (aXs := sU) (bXs := sV) (qXs := sT0) (rXs := sT1)
        hnaPos (by decide) (by omega) (by change 1 ≤ sV.length; omega) (by omega)
        (by change 1 ≤ sT1.length; omega) hvLast hm
      intro sT0' sT1' m1 hsT0' hsT1' _ hrem hm1
      step_pure
      refine wp_load_array64 (base := t1) (xs := sT1')
        (R := array64 u sU ⋆ array64 v sV ⋆ array64 t0 sT0' ⋆ R)
        (i := 0) (by simp [Arg.val]) ((hsT1'.trans hsT1) ▸ hmaxPos)
        (sep_cast hm1 (gcd_sep_pull4 _ _ _ _ _)) ?_
      step_jump; apply hJgu
      refine ⟨sT0', sT1', by omega, by omega, ?_, hm1⟩
      dsimp only
      have h1 : (sT1'[0]'(by omega)).toNat = aCur % bCur := by
        rw [← hTake1 (by omega)]
        simpa [haVal, hbVal] using hrem
      rw [hgvVal, h1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-! ## 4. Top-63-Bit Extraction (`gcdExtract_wp`) -/

set_option linter.unusedVariables false in
private theorem gcdExtract_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {na nb u v t0 t1 : BitVec 64} {Js : Tup Cont [[i64, i64]]}
    {sU sV : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnbGe2 : 2 ≤ nb.toNat) (hnbLe : nb.toNat ≤ na.toNat)
    (hsU : na.toNat ≤ sU.length) (hsV : nb.toNat ≤ sV.length)
    (htopNe : (sU[na.toNat - 1]'(by omega)) ≠ 0#64)
    (hm : (array64 u sU ⋆ array64 v sV ⋆ R) m)
    (hNext :
      let topU := sU[na.toNat - 1]'(by omega)
      let lz := topU.clz
      let uh64 :=
        if lz = 0#64 then topU
        else (topU <<< lz.toNat) ||| ((sU[na.toNat - 2]'(by omega)) >>> (64 - lz.toNat))
      let vh64 :=
        if lz = 0#64 then
          if h : nb.toNat = na.toNat then sV[na.toNat - 1]'(by omega) else 0#64
        else
          if h : nb.toNat = na.toNat then
            ((sV[na.toNat - 1]'(by omega)) <<< lz.toNat) |||
              ((sV[na.toNat - 2]'(by omega)) >>> (64 - lz.toNat))
          else if nb.toNat + 1 = na.toNat then
            (sV[nb.toNat - 1]'(by omega)) >>> (64 - lz.toNat)
          else 0#64
      Js.1 (uh64, vh64, ()) m) :
    wp Γ Q X (gcdExtractExpr na nb u v
      (sU[na.toNat - 1]'(by omega)) (sU[na.toNat - 1]'(by omega)).clz Js) m := by
  let topU := sU[na.toNat - 1]'(by omega)
  let lz := topU.clz
  have hnbGe1 : 1 ≤ nb.toNat := gcd_ge2_to_ge1 hnbGe2
  have hnaGe1 : 1 ≤ na.toNat := Nat.le_trans hnbGe1 hnbLe
  have hnaGe2 : 2 ≤ na.toNat := Nat.le_trans hnbGe2 hnbLe
  have hclz := clz64_bounds_of_ne_zero htopNe; dsimp only at hclz
  have hlzLt : lz.toNat < 64 := hclz.1
  have hlzM : lz.toNat % 64 = lz.toNat := Nat.mod_eq_of_lt hlzLt
  unfold gcdExtractExpr
  step_pure
  by_cases hlz0 : lz = 0#64
  · have hlz0T : (lz == 0#64) = true := beq_iff_eq.mpr hlz0
    refine wp_jnz_true hlz0T ?_
    refine LeanQbe.T.wp_join_group
      (fun (p : Tup Val [i64]) m1 => m1 = m ∧
        p.1 = if h : nb.toNat = na.toNat then sV[na.toNat - 1]'(by omega) else 0#64)
      ?_ ?_
    · intro _ ⟨vh64, ⟨⟩⟩ m1 ⟨hm1, hvh⟩
      subst m1; simp only [Blocks.get_here]; dsimp only at hvh; subst vh64
      step_jump
      simpa [topU, lz, hlz0] using hNext
    · intro Jv hJv
      step_pure
      by_cases hEq : nb.toNat = na.toNat
      · have hEqT : (nb == na) = true := by
          rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq hEq
        refine wp_jnz_true hEqT ?_
        step_pure
        refine wp_load_array64 (base := v) (xs := sV) (R := array64 u sU ⋆ R)
          (i := na.toNat - 1)
          (by dsimp only [Arg.val]; rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                bv64_mul8_sub hnaGe1])
          (gcd_sub1_lt hnaGe1 (hEq ▸ hsV))
          (sep_cast hm (gcd_sep3_pull2 _ _ _)) ?_
        step_jump; apply hJv
        exact ⟨rfl, by simp [hEq]⟩
      · have hEqF : (nb == na) = false := by
          rw [beq_eq_false_iff_ne]; intro h; exact hEq (congrArg BitVec.toNat h)
        refine wp_jnz_false hEqF ?_
        step_jump; apply hJv
        exact ⟨rfl, by simp [hEq]⟩
  · have hlz0F : (lz == 0#64) = false := beq_eq_false_iff_ne.mpr hlz0
    have hlzPos : 0 < lz.toNat := by
      rcases Nat.eq_zero_or_pos lz.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hlz0
      · exact h
    have hrsToNat : (64#64 - lz).toNat = 64 - lz.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlzLt))
    have hrsM : (64#64 - lz).toNat % 64 = 64 - lz.toNat := by
      rw [hrsToNat, Nat.mod_eq_of_lt (by omega)]
    have hrsM2 : (64 - lz.toNat) % 64 = 64 - lz.toNat := Nat.mod_eq_of_lt (by omega)
    have hrsMod : (18446744073709551616 - sU[na.toNat - 1].clz.toNat) % 64 =
        64 - sU[na.toNat - 1].clz.toNat := by
      dsimp only [topU, lz] at hlzLt hlzPos; omega
    dsimp only [topU, lz] at hlzM hrsToNat hrsM hrsM2
    refine wp_jnz_false hlz0F ?_
    step_pure
    refine wp_load_array64 (base := u) (xs := sU) (R := array64 v sV ⋆ R)
      (i := na.toNat - 2)
      (by dsimp only [Arg.val]; rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            bv64_mul8_sub hnaGe2])
      (gcd_sub2_lt hnaGe2 hsU) (sep_cast hm (gcd_sep3_pull1 _ _ _)) ?_
    step_pure
    refine LeanQbe.T.wp_join_group
      (fun (p : Tup Val [i64]) m1 => m1 = m ∧
        p.1 = if h : nb.toNat = na.toNat then
                ((sV[na.toNat - 1]'(by omega)) <<< lz.toNat) |||
                  ((sV[na.toNat - 2]'(by omega)) >>> (64 - lz.toNat))
              else if nb.toNat + 1 = na.toNat then
                (sV[nb.toNat - 1]'(by omega)) >>> (64 - lz.toNat)
              else 0#64)
      ?_ ?_
    · intro _ ⟨vh64, ⟨⟩⟩ m1 ⟨hm1, hvh⟩
      subst m1; simp only [Blocks.get_here]; dsimp only at hvh; subst vh64
      step_jump
      simpa [topU, lz, hlz0, hlzM, hrsMod] using hNext
    · intro Jv hJv
      step_pure
      by_cases hEq : nb.toNat = na.toNat
      · have hEqT : (nb == na) = true := by
          rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq hEq
        refine wp_jnz_true hEqT ?_
        step_pure
        refine wp_load_array64 (base := v) (xs := sV) (R := array64 u sU ⋆ R)
          (i := na.toNat - 1)
          (by dsimp only [Arg.val]; rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                bv64_mul8_sub hnaGe1])
          (gcd_sub1_lt hnaGe1 (hEq ▸ hsV)) (sep_cast hm (gcd_sep3_pull2 _ _ _)) ?_
        step_pure
        refine wp_load_array64 (base := v) (xs := sV) (R := array64 u sU ⋆ R)
          (i := na.toNat - 2)
          (by dsimp only [Arg.val]; rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                bv64_mul8_sub hnaGe2])
          (gcd_sub2_lt hnaGe2 (hEq ▸ hsV)) (sep_cast hm (gcd_sep3_pull2 _ _ _)) ?_
        step_pure; step_jump; apply hJv
        exact ⟨rfl, by simp [hEq, topU, lz, hlzM, hrsMod]⟩
      · have hEqF : (nb == na) = false := by
          rw [beq_eq_false_iff_ne]; intro h; exact hEq (congrArg BitVec.toNat h)
        refine wp_jnz_false hEqF ?_
        -- Nested `if (nb + 1 == na)` join group
        refine LeanQbe.T.wp_join_group
          (fun (p : Tup Val [i64]) m1 => m1 = m ∧
            p.1 = if nb.toNat + 1 = na.toNat then
                    (sV[nb.toNat - 1]'(by omega)) >>> (64 - lz.toNat)
                  else 0#64)
          ?_ ?_
        · intro _ ⟨vh64, ⟨⟩⟩ m1 ⟨hm1, hvh⟩
          subst m1; simp only [Blocks.get_here]; dsimp only at hvh; subst vh64
          step_jump; apply hJv
          exact ⟨rfl, by simp [hEq]⟩
        · intro Jv2 hJv2
          step_pure
          have hnb1ToNat : (nb + 1#64).toNat = nb.toNat + 1 := by
            have hnbLt : nb.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) na.isLt
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt hnbLt]
          by_cases hP1 : nb.toNat + 1 = na.toNat
          · have hP1T : (nb + 1#64 == na) = true := by
              rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hnb1ToNat]; exact hP1
            refine wp_jnz_true hP1T ?_
            step_pure
            refine wp_load_array64 (base := v) (xs := sV) (R := array64 u sU ⋆ R)
              (i := nb.toNat - 1)
              (by dsimp only [Arg.val]; rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                    bv64_mul8_sub hnbGe1])
              (gcd_sub1_lt hnbGe1 hsV) (sep_cast hm (gcd_sep3_pull2 _ _ _)) ?_
            step_pure; step_jump; apply hJv2
            exact ⟨rfl, by simp [hP1, topU, lz, hrsMod]⟩
          · have hP1F : (nb + 1#64 == na) = false := by
              rw [beq_eq_false_iff_ne]; intro h; apply hP1; rw [← hnb1ToNat, h]
            refine wp_jnz_false hP1F ?_
            step_jump; apply hJv2
            exact ⟨rfl, by simp [hP1]⟩

/-! ## 5. Inner 63-Bit Lehmer Matrix Loop (`gcdLehmerInner_wp`) -/

private theorem gcdLehmerInner_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {uh0 vh0 : BitVec 64} {Js : Tup Cont [[i64, i64, i64, i64, i64, i64, Ty.bool]]}
    {u0 v0 S : Nat} {m : Mem 64}
    (hle : v0 ≤ u0)
    (huhGe : 2 ^ 62 ≤ uh0.toNat) (huhLt : uh0.toNat < 2 ^ 63) (hvhLe : vh0.toNat ≤ uh0.toNat)
    (huLo : uh0.toNat * 2 ^ S ≤ u0) (huHi : u0 < (uh0.toNat + 1) * 2 ^ S)
    (hvLo : vh0.toNat * 2 ^ S ≤ v0) (hvHi : v0 < (vh0.toNat + 1) * 2 ^ S)
    (hExit : ∀ (uh vh mA mB mC mD : BitVec 64) (even : Bool) (Uk Vk : Nat),
      LehmerInv u0 v0 S uh0 vh0 uh vh mA mB mC mD even Uk Vk →
      Js.1 (uh, vh, mA, mB, mC, mD, even, ()) m) :
    wp Γ Q X (gcdLehmerInnerExpr uh0 vh0 Js) m := by
  unfold gcdLehmerInnerExpr
  refine wp_loop_inv
    (fun (st : Tup Val [i64, i64, i64, i64, i64, i64, Ty.bool]) mL =>
      mL = m ∧ ∃ Uk Vk,
        LehmerInv u0 v0 S uh0 vh0 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1
          st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 Uk Vk)
    (fun (st : Tup Val [i64, i64, i64, i64, i64, i64, Ty.bool]) _ => st.1.toNat + st.2.1.toNat)
    (fun Jlp hJlp => by
      step_jump; apply hJlp
      exact ⟨rfl, u0, v0, lehmer_inv_init hle huhGe huhLt hvhLe huLo huHi hvLo hvHi⟩)
    ?_
  intro Jlp ⟨uh, vh, mA, mB, mC, mD, even, ⟨⟩⟩ mL ⟨hmL, Uk, Vk, hinv⟩ hRec
  subst mL; dsimp only at hinv
  refine wp_jnz_true rfl ?_
  -- Inner join group (`even` / `!even`) jumping back to `Jlp`
  refine LeanQbe.T.wp_join_group
    (fun (st : Tup Val [i64, i64, i64, i64, i64, i64, Ty.bool]) m1 =>
      m1 = m ∧ st.1.toNat + st.2.1.toNat < uh.toNat + vh.toNat ∧
      ∃ Uk' Vk', LehmerInv u0 v0 S uh0 vh0 st.1 st.2.1 st.2.2.1 st.2.2.2.1
        st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 Uk' Vk')
    ?_ ?_
  · intro _ st m1 ⟨hm1, hlt, Uk', Vk', hinv'⟩
    subst m1; simp only [Blocks.get_here]; step_jump
    exact hRec st m hlt ⟨rfl, Uk', Vk', hinv'⟩
  · intro Jstep hJstep
    have hvh_sub_ne0 : ∀ {x : BitVec 64}, x.toNat < vh.toNat → vh - x ≠ 0#64 := fun hgt h0 => by
      have h1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hgt))
      have h2 := congrArg BitVec.toNat h0; rw [h1] at h2; simp at h2; omega
    have hvh_add_ne0 : ∀ {x : BitVec 64}, 0 < vh.toNat → x.toNat ≤ uh0.toNat → vh + x ≠ 0#64 :=
      fun {x} hvPos hxLe h0 => by
        have hvhLt : vh.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hinv.2.2.2.2.2.1 hinv.2.2.2.2.1
        have h1 : (vh + x).toNat = vh.toNat + x.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have h2 := congrArg BitVec.toNat h0; rw [h1] at h2; simp at h2; omega
    cases even
    · -- `even = false`
      refine wp_jnz_false rfl ?_; step_pure
      by_cases hvhLeD : vh.toNat ≤ mD.toNat
      · refine wp_jnz_true
          (by dsimp only [Arg.val]; rw [BitVec.ule, decide_eq_true_eq]; exact hvhLeD) ?_
        step_jump; exact hExit uh vh mA mB mC mD false Uk Vk hinv
      · have hvhGtD : mD.toNat < vh.toNat := by omega
        refine wp_jnz_false
          (by dsimp only [Arg.val]; rw [BitVec.ule, decide_eq_false_iff_not]; exact hvhLeD) ?_
        step_pure
        by_cases huhLtA : uh.toNat < mA.toNat
        · refine wp_jnz_true
            (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_true_eq]; exact huhLtA) ?_
          step_jump; exact hExit uh vh mA mB mC mD false Uk Vk hinv
        · have huhGeA : mA.toNat ≤ uh.toNat := by omega
          refine wp_jnz_false
            (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_false_iff_not]; exact huhLtA) ?_
          step_pure; rw [wp_let_udiv_eq]; refine ⟨hvh_sub_ne0 hvhGtD, ?_⟩
          step_pure; rw [wp_let_udiv_eq]
          refine ⟨hvh_add_ne0 (by omega) hinv.2.2.2.2.2.2.2.2.2.1, ?_⟩; step_pure
          let q1 := (uh + mB) / (vh - mD); let q2 := (uh - mA) / (vh + mC)
          by_cases hqNe : q1 ≠ q2
          · refine wp_jnz_true (bne_iff_ne.mpr hqNe) ?_
            step_jump; exact hExit uh vh mA mB mC mD false Uk Vk hinv
          · have hqEq : q1 = q2 := Classical.byContradiction hqNe
            refine wp_jnz_false (bne_eq_false_iff_eq.mpr hqEq) ?_; step_pure
            by_cases hq0 : q1 = 0#64
            · refine wp_jnz_true (beq_iff_eq.mpr hq0) ?_
              step_jump; exact hExit uh vh mA mB mC mD false Uk Vk hinv
            · refine wp_jnz_false (beq_eq_false_iff_ne.mpr hq0) ?_
              step_pure; step_jump; apply hJstep
              have hstep := lehmer_step_odd huhLt hvhLe hinv hvhGtD huhGeA hqEq hq0
              exact ⟨rfl, hstep.2, Vk, Uk - q1.toNat * Vk, hstep.1⟩
    · -- `even = true`
      refine wp_jnz_true rfl ?_; step_pure
      by_cases hvhLeC : vh.toNat ≤ mC.toNat
      · refine wp_jnz_true
          (by dsimp only [Arg.val]; rw [BitVec.ule, decide_eq_true_eq]; exact hvhLeC) ?_
        step_jump; exact hExit uh vh mA mB mC mD true Uk Vk hinv
      · have hvhGtC : mC.toNat < vh.toNat := by omega
        refine wp_jnz_false
          (by dsimp only [Arg.val]; rw [BitVec.ule, decide_eq_false_iff_not]; exact hvhLeC) ?_
        step_pure
        by_cases huhLtB : uh.toNat < mB.toNat
        · refine wp_jnz_true
            (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_true_eq]; exact huhLtB) ?_
          step_jump; exact hExit uh vh mA mB mC mD true Uk Vk hinv
        · have huhGeB : mB.toNat ≤ uh.toNat := by omega
          refine wp_jnz_false
            (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_false_iff_not]; exact huhLtB) ?_
          step_pure; rw [wp_let_udiv_eq]; refine ⟨hvh_sub_ne0 hvhGtC, ?_⟩
          step_pure; rw [wp_let_udiv_eq]
          refine ⟨hvh_add_ne0 (by omega) hinv.2.2.2.2.2.2.2.2.2.2.1, ?_⟩; step_pure
          let q1 := (uh + mA) / (vh - mC); let q2 := (uh - mB) / (vh + mD)
          by_cases hqNe : q1 ≠ q2
          · refine wp_jnz_true (bne_iff_ne.mpr hqNe) ?_
            step_jump; exact hExit uh vh mA mB mC mD true Uk Vk hinv
          · have hqEq : q1 = q2 := Classical.byContradiction hqNe
            refine wp_jnz_false (bne_eq_false_iff_eq.mpr hqEq) ?_; step_pure
            by_cases hq0 : q1 = 0#64
            · refine wp_jnz_true (beq_iff_eq.mpr hq0) ?_
              step_jump; exact hExit uh vh mA mB mC mD true Uk Vk hinv
            · refine wp_jnz_false (beq_eq_false_iff_ne.mpr hq0) ?_
              step_pure; step_jump; apply hJstep
              have hstep := lehmer_step_even huhLt hvhLe hinv hvhGtC huhGeB hqEq hq0
              exact ⟨rfl, hstep.2, Vk, Uk - q1.toNat * Vk, hstep.1⟩

/-! ## 6. Cofactor Linear-Combination Loops + Trim + Pointer Swap (`gcdLincombPair_wp`) -/

private theorem lincomb_step_arith {sDst sPos sNeg : List (BitVec 64)}
    {nPos nNeg k : Nat} {cPos cNeg xk yk pPos pNeg : BitVec 64} {br : Bool}
    (hkDst : k < sDst.length) (hnPos : nPos ≤ sPos.length) (hnNeg : nNeg ≤ sNeg.length)
    (hxk : xk = if h : k < nPos then sPos[k]'(Nat.lt_of_lt_of_le h hnPos) else 0#64)
    (hyk : yk = if h : k < nNeg then sNeg[k]'(Nat.lt_of_lt_of_le h hnNeg) else 0#64)
    (hInv : limbsVal (sDst.take k) + cNeg.toNat * limbsVal (sNeg.take (min k nNeg)) +
        2 ^ (64 * k) * pPos.toNat =
      cPos.toNat * limbsVal (sPos.take (min k nPos)) +
        2 ^ (64 * k) * (pNeg.toNat + br.toNat)) :
    let a0 := xk * cPos + pPos + BitVec.ofNat 64 false.toNat
    let ca := p2AddcCarry 64 (xk * cPos) pPos false
    let b0 := yk * cNeg + pNeg + BitVec.ofNat 64 false.toNat
    let cb := p2AddcCarry 64 (yk * cNeg) pNeg false
    let diff := a0 - b0 - BitVec.ofNat 64 br.toNat
    let br' := p2SubbBorrow 64 a0 b0 br
    let pPos' := BitVec.ofNat 64 (xk.toNat * cPos.toNat / 2 ^ 64) + 0#64 + BitVec.ofNat 64 ca.toNat
    let pNeg' := BitVec.ofNat 64 (yk.toNat * cNeg.toNat / 2 ^ 64) + 0#64 + BitVec.ofNat 64 cb.toNat
    limbsVal ((sDst.set k diff).take (k + 1)) +
        cNeg.toNat * limbsVal (sNeg.take (min (k + 1) nNeg)) +
        2 ^ (64 * (k + 1)) * pPos'.toNat =
      cPos.toNat * limbsVal (sPos.take (min (k + 1) nPos)) +
        2 ^ (64 * (k + 1)) * (pNeg'.toNat + br'.toNat) := by
  dsimp only [p2AddcCarry, p2SubbBorrow]
  have hstep := congrArg (2 ^ (64 * k) * ·) (lincomb_sub_step_nat xk yk cPos cNeg pPos pNeg br)
  simp only [Nat.mul_add, ← Nat.mul_assoc] at hstep
  rw [limbsVal_take_set_succ sDst _ hkDst, limbsVal_take_min_succ sPos hnPos,
    limbsVal_take_min_succ sNeg hnNeg, show 2 ^ (64 * (k + 1)) = 2 ^ (64 * k) * 2 ^ 64 by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)]
  have hxv : (if h : k < nPos then sPos[k]'(Nat.lt_of_lt_of_le h hnPos) else 0#64).toNat =
      xk.toNat := by rw [hxk]
  have hyv : (if h : k < nNeg then sNeg[k]'(Nat.lt_of_lt_of_le h hnNeg) else 0#64).toNat =
      yk.toNat := by rw [hyk]
  rw [hxv, hyv]
  simp only [Nat.mul_add] at hInv hstep ⊢; grind

private theorem trim_len_and_val {xs : List (BitVec 64)} {n val : Nat}
    (hn : n ≤ xs.length) (hval : limbsVal (xs.take n) = val) :
    trimLenLoop xs n = limbLenNat val ∧ limbsVal (xs.take (limbLenNat val)) = val := by
  have htl : trimLenLoop xs n = limbLenNat val := by
    rw [← hval]; exact (limbLenNat_trimLenLoop hn).symm
  exact ⟨htl, by rw [← htl, ← hval]; exact limbsVal_trimLenLoop xs n hn⟩

set_option linter.unusedVariables false in
private theorem gcdLincombPair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {na nb u v t0 t1 p1 n1 p2 n2 cA cB cC cD : BitVec 64}
    {Js : Tup Cont [[i64, i64, i64, i64, i64, i64]]}
    {sP1 sP2 sT0 sT1 : List (BitVec 64)} {maxn Uk Vk : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hnaLe : na.toNat ≤ maxn) (hn1Le : n1.toNat ≤ na.toNat) (hn2Le : n2.toNat ≤ na.toNat)
    (hsP1 : sP1.length = maxn) (hsP2 : sP2.length = maxn)
    (hsT0 : sT0.length = maxn) (hsT1 : sT1.length = maxn)
    (hUeq : Uk + cB.toNat * limbsVal (sP2.take n2.toNat) = cA.toNat * limbsVal (sP1.take n1.toNat))
    (hVeq : Vk + cC.toNat * limbsVal (sP1.take n1.toNat) = cD.toNat * limbsVal (sP2.take n2.toNat))
    (hUlt : Uk < 2 ^ (64 * na.toNat)) (hVlt : Vk < 2 ^ (64 * na.toNat))
    (hm : (array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R) m)
    (hNext : ∀ (sT0' sT1' : List (BitVec 64)) (m' : Mem 64),
      sT0'.length = maxn → sT1'.length = maxn →
      limbsVal (sT0'.take (limbLenNat Uk)) = Uk →
      limbsVal (sT1'.take (limbLenNat Vk)) = Vk →
      (array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t0 sT0' ⋆ array64 t1 sT1' ⋆ R) m' →
      Js.1 (BitVec.ofNat 64 (limbLenNat Uk), BitVec.ofNat 64 (limbLenNat Vk),
        t0, t1, u, v, ()) m') :
    wp Γ Q X (gcdLincombPairExpr na u v t0 t1 Js p1 n1 p2 n2 cA cB cC cD) m := by
  unfold gcdLincombPairExpr
  -- Loop 1: `t0[k] = (cA * p1[k] - cB * p2[k])`
  refine wp_loop_inv
    (fun (st : Tup Val [i64, i64, i64, Ty.bool]) m1 =>
      ∃ (kNat : Nat) (sT0c : List (BitVec 64)),
        kNat ≤ na.toNat ∧ st.1 = BitVec.ofNat 64 kNat ∧ sT0c.length = maxn ∧
        limbsVal (sT0c.take kNat) + cB.toNat * limbsVal (sP2.take (min kNat n2.toNat)) +
          2 ^ (64 * kNat) * st.2.1.toNat =
        cA.toNat * limbsVal (sP1.take (min kNat n1.toNat)) +
          2 ^ (64 * kNat) * (st.2.2.1.toNat + st.2.2.2.1.toNat) ∧
        (array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t0 sT0c ⋆ array64 t1 sT1 ⋆ R) m1)
    (fun (st : Tup Val [i64, i64, i64, Ty.bool]) _ => na.toNat - st.1.toNat)
    (fun J1 hJ1 => by
      step_jump; apply hJ1
      exact ⟨0, sT0, Nat.zero_le _, rfl, hsT0, by simp, hm⟩)
    ?_
  intro J1 ⟨kBv, pAc, pBc, br0, ⟨⟩⟩ m1 ⟨kNat, sT0c, hkLe, hkEq, hsT0c, hInv1, hm1⟩ hRec1
  dsimp only at hkEq hInv1; subst kBv
  have hkLt64 : kNat < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe na.isLt
  have hkToNat : (BitVec.ofNat 64 kNat).toNat = kNat := bv_toNat_ofNat_lt hkLt64
  step_pure
  by_cases hkLt : kNat < na.toNat
  · have hkLtT0 : kNat < sT0c.length := hsT0c.symm ▸ Nat.lt_of_lt_of_le hkLt hnaLe
    have hn1P1 : n1.toNat ≤ sP1.length := hsP1.symm ▸ Nat.le_trans hn1Le hnaLe
    have hn2P2 : n2.toNat ≤ sP2.length := hsP2.symm ▸ Nat.le_trans hn2Le hnaLe
    have hk1Le : kNat + 1 ≤ na.toNat := hkLt
    have hk1Lt64 : kNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hkLt na.isLt
    have hT : (BitVec.ofNat 64 kNat).ult na = true := by
      rw [BitVec.ult, decide_eq_true_eq, hkToNat]; exact hkLt
    refine wp_jnz_true hT ?_
    -- Load `xk = (k < n1) ? p1[k] : 0`
    refine LeanQbe.T.wp_join_group
      (fun (px : Tup Val [i64]) mX =>
        mX = m1 ∧
          px.1 = if h : kNat < n1.toNat then sP1[kNat]'(Nat.lt_of_lt_of_le h hn1P1) else 0#64)
      ?_ ?_
    · intro _ ⟨xk, ⟨⟩⟩ mX ⟨hmX, hxk⟩
      subst mX; simp only [Blocks.get_here]; dsimp only at hxk
      -- Load `yk = (k < n2) ? p2[k] : 0`
      refine LeanQbe.T.wp_join_group
        (fun (py : Tup Val [i64]) mY =>
          mY = m1 ∧
            py.1 = if h : kNat < n2.toNat then sP2[kNat]'(Nat.lt_of_lt_of_le h hn2P2) else 0#64)
        ?_ ?_
      · intro _ ⟨yk, ⟨⟩⟩ mY ⟨hmY, hyk⟩
        subst mY; simp only [Blocks.get_here]; dsimp only at hyk
        step_pure
        refine wp_store_array64 (base := t0) (xs := sT0c)
          (R := array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t1 sT1 ⋆ R)
          (i := kNat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) hkLtT0
          (sep_cast hm1 (gcd_sep_pull3 _ _ _ _ _)) ?_
        intro m1' hm1'
        step_pure; step_jump
        have hkp1 : BitVec.ofNat 64 kNat + 1#64 = BitVec.ofNat 64 (kNat + 1) :=
          bv64_ofNat_add_eq kNat 1
        apply hRec1
        · dsimp only; rw [hkp1, bv_toNat_ofNat_lt hk1Lt64, hkToNat]
          exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self kNat)
        · let diff0 := (xk * cA + pAc + BitVec.ofNat 64 false.toNat) -
              (yk * cB + pBc + BitVec.ofNat 64 false.toNat) - BitVec.ofNat 64 br0.toNat
          refine ⟨kNat + 1, sT0c.set kNat diff0, hk1Le, hkp1, by rw [List.length_set, hsT0c],
            lincomb_step_arith hkLtT0 hn1P1 hn2P2 hxk hyk hInv1,
            sep_cast hm1'
              (by dsimp only [Arg.val, diff0]; exact (gcd_sep_pull3 _ _ _ _ _).symm)⟩
      · intro Jy hJy
        step_pure
        by_cases h2 : kNat < n2.toNat
        · refine wp_jnz_true
            (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_true_eq, hkToNat]; exact h2) ?_
          step_pure
          refine wp_load_array64 (base := p2) (xs := sP2)
            (R := array64 p1 sP1 ⋆ array64 t0 sT0c ⋆ array64 t1 sT1 ⋆ R)
            (i := kNat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
            (Nat.lt_of_lt_of_le h2 hn2P2)
            (sep_cast hm1 (gcd_sep_pull2 _ _ _ _ _)) ?_
          step_jump; apply hJy; exact ⟨rfl, by simp [h2]⟩
        · refine wp_jnz_false (by
              dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_false_iff_not, hkToNat]; exact h2) ?_
          step_jump; apply hJy; exact ⟨rfl, by simp [h2]⟩
    · intro Jx hJx
      step_pure
      by_cases h1 : kNat < n1.toNat
      · refine wp_jnz_true
          (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_true_eq, hkToNat]; exact h1) ?_
        step_pure
        refine wp_load_array64 (base := p1) (xs := sP1)
          (R := array64 p2 sP2 ⋆ array64 t0 sT0c ⋆ array64 t1 sT1 ⋆ R)
          (i := kNat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
          (Nat.lt_of_lt_of_le h1 hn1P1)
          (sep_cast hm1 (gcd_sep_pull1 _ _ _ _ _)) ?_
        step_jump; apply hJx; exact ⟨rfl, by simp [h1]⟩
      · refine wp_jnz_false
          (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_false_iff_not, hkToNat]; exact h1) ?_
        step_jump; apply hJx; exact ⟨rfl, by simp [h1]⟩
  · -- Exit Loop 1 (`kNat = na.toNat`): exact `limbsVal (sT0c.take na.toNat) = Uk`
    have hkEqNa : kNat = na.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hkLt)
    subst hkEqNa
    have hF : (BitVec.ofNat 64 na.toNat).ult na = false := by
      rw [BitVec.ult, decide_eq_false_iff_not, hkToNat]; exact hkLt
    refine wp_jnz_false hF ?_
    rw [Nat.min_eq_right hn1Le, Nat.min_eq_right hn2Le] at hInv1
    have hT0Val : limbsVal (sT0c.take na.toNat) = Uk :=
      lincomb_sub_finish_nat hUeq hUlt hInv1
    -- Loop 2: `t1[k] = (cD * p2[k] - cC * p1[k])`
    refine wp_loop_inv
      (fun (st : Tup Val [i64, i64, i64, Ty.bool]) m2 =>
        ∃ (kNat : Nat) (sT1c : List (BitVec 64)),
          kNat ≤ na.toNat ∧ st.1 = BitVec.ofNat 64 kNat ∧ sT1c.length = maxn ∧
          limbsVal (sT1c.take kNat) + cC.toNat * limbsVal (sP1.take (min kNat n1.toNat)) +
            2 ^ (64 * kNat) * st.2.1.toNat =
          cD.toNat * limbsVal (sP2.take (min kNat n2.toNat)) +
            2 ^ (64 * kNat) * (st.2.2.1.toNat + st.2.2.2.1.toNat) ∧
          (array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t0 sT0c ⋆ array64 t1 sT1c ⋆ R) m2)
      (fun (st : Tup Val [i64, i64, i64, Ty.bool]) _ => na.toNat - st.1.toNat)
      (fun J2 hJ2 => by
        step_jump; apply hJ2
        exact ⟨0, sT1, Nat.zero_le _, rfl, hsT1, by simp, hm1⟩)
      ?_
    intro J2 ⟨k2Bv, pDc, pCc, br1, ⟨⟩⟩ m2 ⟨k2Nat, sT1c, hk2Le, hk2Eq, hsT1c, hInv2, hm2⟩ hRec2
    dsimp only at hk2Eq hInv2; subst k2Bv
    have hk2Lt64 : k2Nat < 2 ^ 64 := Nat.lt_of_le_of_lt hk2Le na.isLt
    have hk2ToNat : (BitVec.ofNat 64 k2Nat).toNat = k2Nat := bv_toNat_ofNat_lt hk2Lt64
    step_pure
    by_cases hk2Lt : k2Nat < na.toNat
    · have hk2LtT1 : k2Nat < sT1c.length := hsT1c.symm ▸ Nat.lt_of_lt_of_le hk2Lt hnaLe
      have hn1P1 : n1.toNat ≤ sP1.length := hsP1.symm ▸ Nat.le_trans hn1Le hnaLe
      have hn2P2 : n2.toNat ≤ sP2.length := hsP2.symm ▸ Nat.le_trans hn2Le hnaLe
      have hk2_1Le : k2Nat + 1 ≤ na.toNat := hk2Lt
      have hk2_1Lt64 : k2Nat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hk2Lt na.isLt
      have h2T : (BitVec.ofNat 64 k2Nat).ult na = true := by
        rw [BitVec.ult, decide_eq_true_eq, hk2ToNat]; exact hk2Lt
      refine wp_jnz_true h2T ?_
      refine LeanQbe.T.wp_join_group
        (fun (px : Tup Val [i64]) mX =>
          mX = m2 ∧
            px.1 = if h : k2Nat < n1.toNat then sP1[k2Nat]'(Nat.lt_of_lt_of_le h hn1P1) else 0#64)
        ?_ ?_
      · intro _ ⟨xk, ⟨⟩⟩ mX ⟨hmX, hxk⟩
        subst mX; simp only [Blocks.get_here]; dsimp only at hxk
        refine LeanQbe.T.wp_join_group
          (fun (py : Tup Val [i64]) mY =>
            mY = m2 ∧
              py.1 = if h : k2Nat < n2.toNat then sP2[k2Nat]'(Nat.lt_of_lt_of_le h hn2P2) else 0#64)
          ?_ ?_
        · intro _ ⟨yk, ⟨⟩⟩ mY ⟨hmY, hyk⟩
          subst mY; simp only [Blocks.get_here]; dsimp only at hyk
          step_pure
          refine wp_store_array64 (base := t1) (xs := sT1c)
            (R := array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t0 sT0c ⋆ R)
            (i := k2Nat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq]) hk2LtT1
            (sep_cast hm2 (gcd_sep_pull4 _ _ _ _ _)) ?_
          intro m2' hm2'
          step_pure; step_jump
          have hk2p1 : BitVec.ofNat 64 k2Nat + 1#64 = BitVec.ofNat 64 (k2Nat + 1) :=
            bv64_ofNat_add_eq k2Nat 1
          apply hRec2
          · dsimp only; rw [hk2p1, bv_toNat_ofNat_lt hk2_1Lt64, hk2ToNat]
            exact Nat.sub_lt_sub_left hk2Lt (Nat.lt_succ_self k2Nat)
          · let diff1 := (yk * cD + pDc + BitVec.ofNat 64 false.toNat) -
                (xk * cC + pCc + BitVec.ofNat 64 false.toNat) - BitVec.ofNat 64 br1.toNat
            refine ⟨k2Nat + 1, sT1c.set k2Nat diff1, hk2_1Le, hk2p1,
              by rw [List.length_set, hsT1c],
              lincomb_step_arith hk2LtT1 hn2P2 hn1P1 hyk hxk hInv2,
              sep_cast hm2'
                (by dsimp only [Arg.val, diff1]; exact (gcd_sep_pull4 _ _ _ _ _).symm)⟩
        · intro Jy hJy
          step_pure
          by_cases h2 : k2Nat < n2.toNat
          · refine wp_jnz_true
              (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_true_eq, hk2ToNat]; exact h2) ?_
            step_pure
            refine wp_load_array64 (base := p2) (xs := sP2)
              (R := array64 p1 sP1 ⋆ array64 t0 sT0c ⋆ array64 t1 sT1c ⋆ R)
              (i := k2Nat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
              (Nat.lt_of_lt_of_le h2 hn2P2)
              (sep_cast hm2 (gcd_sep_pull2 _ _ _ _ _)) ?_
            step_jump; apply hJy; exact ⟨rfl, by simp [h2]⟩
          · refine wp_jnz_false (by
                dsimp only [Arg.val]
                rw [BitVec.ult, decide_eq_false_iff_not, hk2ToNat]; exact h2) ?_
            step_jump; apply hJy; exact ⟨rfl, by simp [h2]⟩
      · intro Jx hJx
        step_pure
        by_cases h1 : k2Nat < n1.toNat
        · refine wp_jnz_true
            (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_true_eq, hk2ToNat]; exact h1) ?_
          step_pure
          refine wp_load_array64 (base := p1) (xs := sP1)
            (R := array64 p2 sP2 ⋆ array64 t0 sT0c ⋆ array64 t1 sT1c ⋆ R)
            (i := k2Nat) (by dsimp only [Arg.val]; rw [bv64_mul8_ofNat_eq])
            (Nat.lt_of_lt_of_le h1 hn1P1)
            (sep_cast hm2 (gcd_sep_pull1 _ _ _ _ _)) ?_
          step_jump; apply hJx; exact ⟨rfl, by simp [h1]⟩
        · refine wp_jnz_false (by
              dsimp only [Arg.val]
              rw [BitVec.ult, decide_eq_false_iff_not, hk2ToNat]; exact h1) ?_
          step_jump; apply hJx; exact ⟨rfl, by simp [h1]⟩
    · -- Exit Loop 2 (`k2Nat = na.toNat`): two `bn_trim` calls + pointer-swap jump!
      have hk2EqNa : k2Nat = na.toNat := Nat.le_antisymm hk2Le (Nat.le_of_not_lt hk2Lt)
      subst hk2EqNa
      refine wp_jnz_false
        (by dsimp only [Arg.val]; rw [BitVec.ult, decide_eq_false_iff_not, hk2ToNat]
            exact hk2Lt) ?_
      rw [Nat.min_eq_right hn1Le, Nat.min_eq_right hn2Le] at hInv2
      have hnaT0 : na.toNat ≤ sT0c.length := hsT0c.symm ▸ hnaLe
      have hnaT1 : na.toNat ≤ sT1c.length := hsT1c.symm ▸ hnaLe
      obtain ⟨htlU, hUkTake⟩ := trim_len_and_val hnaT0 hT0Val
      obtain ⟨htlV, hVkTake⟩ := trim_len_and_val hnaT1
        (lincomb_sub_finish_nat hVeq hVlt hInv2)
      apply bn_trim_call_wp Γ hTrim (xs := sT0c)
        (R := array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t1 sT1c ⋆ R) hnaT0
        (sep_cast hm2 (gcd_sep_pull3 _ _ _ _ _))
      dsimp only; rw [htlU]
      apply bn_trim_call_wp Γ hTrim (xs := sT1c)
        (R := array64 p1 sP1 ⋆ array64 p2 sP2 ⋆ array64 t0 sT0c ⋆ R) hnaT1
        (sep_cast hm2 (gcd_sep_pull4 _ _ _ _ _))
      dsimp only; rw [htlV]; step_jump
      exact hNext sT0c sT1c m2 hsT0c hsT1c hUkTake hVkTake hm2

/-! ## 7. Outer Lehmer GCD Loop (`gcdWhileLoop_wp`) -/

public theorem gcdWhileLoop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {scr u0 v0 t00 t10 na0 nb0 : BitVec 64}
    {Js : Tup Cont [[i64, i64, i64, i64, i64, i64]]}
    {sU0 sV0 sT00 sT10 : List (BitVec 64)} {maxn a0 b0 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hmaxLt : maxn < 2 ^ 64)
    (ha0Pos : 0 < a0) (hb0Le : b0 ≤ a0)
    (hna0 : na0 = BitVec.ofNat 64 (limbLenNat a0))
    (hnb0 : nb0 = BitVec.ofNat 64 (limbLenNat b0))
    (hna0Le : limbLenNat a0 ≤ maxn) (hnb0Le : limbLenNat b0 ≤ maxn)
    (hsU0 : sU0.length = maxn) (hsV0 : sV0.length = maxn)
    (hsT00 : sT00.length = maxn) (hsT10 : sT10.length = maxn)
    (ha0Val : limbsVal (sU0.take (limbLenNat a0)) = a0)
    (hb0Val : limbsVal (sV0.take (limbLenNat b0)) = b0)
    (hPerm0 : GcdBufPerm scr maxn u0 v0 t00 t10)
    (hm : (array64 u0 sU0 ⋆ array64 v0 sV0 ⋆ array64 t00 sT00 ⋆ array64 t10 sT10 ⋆ R) m)
    (hBreak : ∀ (na' nb' u' v' t0' t1' : BitVec 64)
      (sU' sV' sT0' sT1' : List (BitVec 64)) (m' : Mem 64),
      sU'.length = maxn → sV'.length = maxn → sT0'.length = maxn → sT1'.length = maxn →
      na'.toNat ≤ maxn →
      limbsVal (sU'.take na'.toNat) = Nat.gcd a0 b0 →
      GcdBufPerm scr maxn u' v' t0' t1' →
      (array64 u' sU' ⋆ array64 v' sV' ⋆ array64 t0' sT0' ⋆ array64 t1' sT1' ⋆ R) m' →
      Js.1 (na', nb', u', v', t0', t1', ()) m') :
    wp Γ Q X (gcdWhileLoopExpr t00 t10 na0 nb0 u0 v0 Js) m := by
  unfold gcdWhileLoopExpr
  let Inv : Tup Val [i64, i64, i64, i64, i64, i64] → Mem 64 → Prop := fun st mL =>
    match st with
    | (na, nb, u, v, t0, t1, ()) =>
      ∃ aCur bCur sU sV sT0 sT1,
        0 < aCur ∧ bCur ≤ aCur ∧ Nat.gcd aCur bCur = Nat.gcd a0 b0 ∧
        na = BitVec.ofNat 64 (limbLenNat aCur) ∧
        nb = BitVec.ofNat 64 (limbLenNat bCur) ∧
        limbLenNat aCur ≤ maxn ∧ limbLenNat bCur ≤ maxn ∧
        sU.length = maxn ∧ sV.length = maxn ∧ sT0.length = maxn ∧ sT1.length = maxn ∧
        limbsVal (sU.take (limbLenNat aCur)) = aCur ∧
        limbsVal (sV.take (limbLenNat bCur)) = bCur ∧
        GcdBufPerm scr maxn u v t0 t1 ∧
        (array64 u sU ⋆ array64 v sV ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R) mL
  let μ : Tup Val [i64, i64, i64, i64, i64, i64] → Mem 64 → Nat := fun st mL =>
    readLimbsVal mL st.2.2.2.1 st.2.1.toNat
  refine wp_loop_inv Inv μ
    (fun Jlp hJlp => by
      step_jump; apply hJlp
      exact ⟨a0, b0, sU0, sV0, sT00, sT10, ha0Pos, hb0Le, rfl, hna0, hnb0, hna0Le, hnb0Le,
        hsU0, hsV0, hsT00, hsT10, ha0Val, hb0Val, hPerm0, hm⟩)
    ?_
  intro Jlp ⟨na, nb, u, v, t0, t1, ⟨⟩⟩ mL hinv hRec
  rcases hinv with ⟨aCur, bCur, sU, sV, sT0, sT1, haPos, hbLeA, hgcdEq, hnaEq, hnbEq,
    hnaLe, hnbLe, hsU, hsV, hsT0, hsT1, haVal, hbVal, hPerm, hmL⟩
  have hnaToNat : na.toNat = limbLenNat aCur := by
    rw [hnaEq, bv_toNat_ofNat_lt (gcd_lt64_of_le hnaLe hmaxLt)]
  have hnbToNat : nb.toNat = limbLenNat bCur := by
    rw [hnbEq, bv_toNat_ofNat_lt (gcd_lt64_of_le hnbLe hmaxLt)]
  have hnbLeNa : nb.toNat ≤ na.toNat := by
    rw [hnaToNat, hnbToNat]; exact limbLenNat_mono hbLeA
  have hnaLe' : na.toNat ≤ maxn := hnaToNat ▸ hnaLe
  have hnbLe' : nb.toNat ≤ maxn := hnbToNat ▸ hnbLe
  have hnaS : na.toNat ≤ sU.length := hsU.symm ▸ hnaLe'
  have hnbS : nb.toNat ≤ sV.length := hsV.symm ▸ hnbLe'
  have hnaT0 : na.toNat ≤ sT0.length := hsT0.symm ▸ hnaLe'
  have hnbT1 : nb.toNat ≤ sT1.length := hsT1.symm ▸ hnbLe'
  have hμEq : μ (na, nb, u, v, t0, t1, ()) mL = bCur := by
    dsimp [μ]; rw [hnbToNat]
    rw [readLimbsVal_eq_of_array64 (xs := sV)
      (R := array64 u sU ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R)
      (sep_cast hmL (gcd_sep_pull2 _ _ _ _ _)) (hsV ▸ hnbLe)]
    exact hbVal
  step_pure
  by_cases hb0 : bCur = 0
  · have hnb0 : limbLenNat bCur = 0 := by rw [hb0, limbLenNat_zero]
    have hgtF : (0#64 : BitVec 64).ult nb = false := by
      rw [hnbEq, hnb0]; decide
    refine wp_jnz_false hgtF ?_
    step_jump
    refine hBreak na nb u v t0 t1 sU sV sT0 sT1 mL hsU hsV hsT0 hsT1 (by omega) ?_ hPerm hmL
    rw [hnaToNat, haVal, ← hgcdEq, hb0, Nat.gcd_zero_right]
  · have hbPos : 0 < bCur := Nat.pos_of_ne_zero hb0
    have hnbPos : 0 < limbLenNat bCur := limbLenNat_pos_iff.mpr hbPos
    have hnaPos : 0 < limbLenNat aCur := limbLenNat_pos_iff.mpr haPos
    have hmaxPos : 0 < maxn := Nat.lt_of_lt_of_le hnaPos hnaLe
    have hgtT : (0#64 : BitVec 64).ult nb = true := by
      rw [BitVec.ult, decide_eq_true_eq, hnbToNat]; exact hnbPos
    refine wp_jnz_true hgtT ?_
    step_pure
    by_cases hnb1 : nb.toNat = 1
    · have hnb1T : (nb == 1#64) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hnb1]
      refine wp_jnz_true hnb1T ?_
      have hnaGe1 : 1 ≤ na.toNat := Nat.le_trans (hnbToNat ▸ hnbPos) hnbLeNa
      refine gcdNb1_wp hDivMod (aCur := aCur) (bCur := bCur) hnaGe1 hnaLe' hmaxPos
        hsU hsV hsT0 hsT1 (by rw [hnaToNat]; exact haVal)
        (by rw [← hnb1, hnbToNat]; exact hbVal) hbPos hmL ?_
      intro sU' sT0' sT1' m' hsU' hsT0' hsT1' hTake1 hm'
      refine hBreak 1#64 nb u v t0 t1 sU' sV sT0' sT1' m' hsU' hsV hsT0' hsT1'
        (by simp; exact Nat.succ_le_of_lt hmaxPos) ?_ hPerm hm'
      change limbsVal (sU'.take 1) = Nat.gcd a0 b0
      rw [hTake1, hgcdEq]
    · have hnb1F : (nb == 1#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hnb1; rw [h]; decide
      have hnbGe2 : 2 ≤ nb.toNat := by omega
      have hnaGe1 : 1 ≤ na.toNat := Nat.le_trans (gcd_ge2_to_ge1 hnbGe2) hnbLeNa
      have hnbGe1 : 1 ≤ nb.toNat := gcd_ge2_to_ge1 hnbGe2
      refine wp_jnz_false hnb1F ?_
      step_pure
      have htopNe : sU[na.toNat - 1]'(gcd_sub1_lt hnaGe1 hnaS) ≠ 0#64 := by
        have hbang : sU[na.toNat - 1]! ≠ 0#64 := by
          rw [hnaToNat]
          exact limb_last_nonzero_of_limbLenNat (hsU.symm ▸ hnaLe) hnaPos (by rw [haVal])
        simpa [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (gcd_sub1_lt hnaGe1 hnaS)] using hbang
      -- Load `top_u = u[na - 1]` and compute `lz = c0_clz64(top_u)`
      refine wp_load_array64 (base := u) (xs := sU)
        (R := array64 v sV ⋆ array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R)
        (i := na.toNat - 1)
        (by dsimp only [Arg.val]; rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
              bv64_mul8_sub hnaGe1])
        (gcd_sub1_lt hnaGe1 hnaS) (sep_cast hmL (gcd_sep_pull1 _ _ _ _ _)) ?_
      step_pure
      let topU := sU[na.toNat - 1]'(by omega)
      let lz := topU.clz
      let uh64Val :=
        if lz = 0#64 then topU
        else (topU <<< lz.toNat) ||| ((sU[na.toNat - 2]'(by omega)) >>> (64 - lz.toNat))
      let vh64Val :=
        if lz = 0#64 then
          if h : nb.toNat = na.toNat then sV[na.toNat - 1]'(by omega) else 0#64
        else
          if h : nb.toNat = na.toNat then
            ((sV[na.toNat - 1]'(by omega)) <<< lz.toNat) |||
              ((sV[na.toNat - 2]'(by omega)) >>> (64 - lz.toNat))
          else if nb.toNat + 1 = na.toNat then
            (sV[nb.toNat - 1]'(by omega)) >>> (64 - lz.toNat)
          else 0#64
      have haTake : limbsVal (sU.take na.toNat) = aCur := by rw [hnaToNat]; exact haVal
      have hbTake : limbsVal (sV.take nb.toNat) = bCur := by rw [hnbToNat]; exact hbVal
      have hextr := lehmer_extract_top63 (uXs := sU) (vXs := sV) hnbGe2 hnbLeNa
        (by omega) (by omega) htopNe
        (by rw [haTake, hbTake]; exact hbLeA)
      dsimp only at hextr
      rw [haTake, hbTake] at hextr
      -- Join group for `(uh64, vh64)`
      refine LeanQbe.T.wp_join_group
        (fun (p : Tup Val [i64, i64]) mE => mE = mL ∧ p.1 = uh64Val ∧ p.2.1 = vh64Val)
        ?_ ?_
      · intro _ ⟨uh64, vh64, ⟨⟩⟩ mE ⟨hmE, huh64, hvh64⟩
        subst mE; simp only [Blocks.get_here]; dsimp only at huh64 hvh64; subst uh64; subst vh64
        step_pure
        -- Join group for exiting inner `while (true)` Lehmer loop
        let S := 64 * (na.toNat - 1) - lz.toNat + 1
        refine LeanQbe.T.wp_join_group
          (fun (st : Tup Val [i64, i64, i64, i64, i64, i64, Ty.bool]) mI =>
            mI = mL ∧ ∃ Uk Vk,
              LehmerInv aCur bCur S (uh64Val >>> 1) (vh64Val >>> 1)
                st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 Uk Vk)
          ?_ ?_
        · intro _ ⟨uh, vh, mA, mB, mC, mD, even, ⟨⟩⟩ mI ⟨hmI, Uk, Vk, hLInv⟩
          subst mI; simp only [Blocks.get_here]; dsimp only at hLInv
          -- Join group for `if (mB == 0)` vs `else` -> next outer iteration
          refine LeanQbe.T.wp_join_group
            (fun (nxt : Tup Val [i64, i64, i64, i64, i64, i64]) mN =>
              μ nxt mN < bCur ∧ Inv nxt mN)
            ?_ ?_
          · intro _ nxt mN ⟨hμLt, hInvN⟩
            simp only [Blocks.get_here]; step_jump
            exact hRec nxt mN (by rw [hμEq]; exact hμLt) hInvN
          · intro Jnext hJnext
            step_pure
            by_cases hmB0 : mB = 0#64
            · -- Fallback: `bn_divmod(u, na, v, nb, t0, t1); rn = bn_trim(t1, nb); 3-cycle swap`
              have hmB0T : (mB == 0#64) = true := beq_iff_eq.mpr hmB0
              refine wp_jnz_true hmB0T ?_
              have hvLast : sV[nb.toNat - 1]! ≠ 0#64 := by
                rw [hnbToNat]
                exact limb_last_nonzero_of_limbLenNat (hsV.symm ▸ hnbLe) hnbPos (by rw [hbVal])
              apply bn_divmod_call_wp Γ hDivMod (aXs := sU) (bXs := sV) (qXs := sT0) (rXs := sT1)
                hnaGe1 hnbGe1 hnaS hnbS hnaT0 hnbT1 hvLast hmL
              intro sT0' sT1' m1 hsT0' hsT1' _ hrem hm1
              have hnbT1' : nb.toNat ≤ sT1'.length := (hsT1'.trans hsT1).symm ▸ hnbLe'
              rw [hnaToNat, hnbToNat, haVal, hbVal] at hrem
              apply bn_trim_call_wp Γ hTrim (xs := sT1')
                (R := array64 u sU ⋆ array64 v sV ⋆ array64 t0 sT0' ⋆ R) hnbT1'
                (sep_cast hm1 (gcd_sep_pull4 _ _ _ _ _))
              dsimp only
              have htlRem : trimLenLoop sT1' nb.toNat = limbLenNat (aCur % bCur) := by
                rw [← hrem, ← hnbToNat]
                exact (limbLenNat_trimLenLoop (xs := sT1') (n := nb.toNat) hnbT1').symm
              have hremTake : limbsVal (sT1'.take (limbLenNat (aCur % bCur))) = aCur % bCur := by
                rw [← htlRem, ← hrem, ← hnbToNat]
                exact limbsVal_trimLenLoop sT1' nb.toNat hnbT1'
              rw [htlRem]
              step_jump; apply hJnext
              have hremLt : aCur % bCur < bCur := Nat.mod_lt aCur hbPos
              have hremLe : limbLenNat (aCur % bCur) ≤ maxn :=
                Nat.le_trans (limbLenNat_mono (Nat.le_of_lt hremLt)) hnbLe
              have hremToNat : (BitVec.ofNat 64 (limbLenNat (aCur % bCur))).toNat =
                  limbLenNat (aCur % bCur) :=
                bv_toNat_ofNat_lt (gcd_lt64_of_le hremLe hmaxLt)
              have hm1Swap :
                  (array64 v sV ⋆ array64 t1 sT1' ⋆ array64 t0 sT0' ⋆ array64 u sU ⋆ R) m1 :=
                sep_cast hm1 (gcd_sep_cycle2431 _ _ _ _ _)
              refine ⟨?_, bCur, aCur % bCur, sV, sT1', sT0', sU, hbPos, Nat.le_of_lt hremLt, ?_,
                hnbEq, rfl, hnbLe, hremLe, hsV, hsT1'.trans hsT1, hsT0'.trans hsT0, hsU,
                hbVal, hremTake, hPerm.cycle_uvt1, hm1Swap⟩
              · dsimp [μ]; rw [hremToNat]
                rw [readLimbsVal_eq_of_array64 (xs := sT1')
                  (R := array64 v sV ⋆ array64 t0 sT0' ⋆ array64 u sU ⋆ R)
                  (sep_cast hm1Swap (gcd_sep_pull2 _ _ _ _ _))
                  ((hsT1'.trans hsT1) ▸ hremLe), hremTake]
                exact hremLt
              · rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hgcdEq
            · -- Lehmer cofactor application (`mB != 0`)
              have hmB0F : (mB == 0#64) = false := beq_eq_false_iff_ne.mpr hmB0
              refine wp_jnz_false hmB0F ?_
              -- Collapse all 8 `even ? x : y` ternaries instantaneously!
              repeat refine wp_ternary_bool ?_
              have hUkLe : Uk ≤ aCur := hLInv.2.2.1
              have hVkLeUk : Vk ≤ Uk := hLInv.1
              have hVkLtB : Vk < bCur := hLInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hmB0
              have hUkPos : 0 < Uk := by
                rcases Nat.eq_zero_or_pos Uk with h0 | hpos
                · exfalso
                  have hVk0 : Vk = 0 := by omega
                  have hg0 : Nat.gcd aCur bCur = 0 := by
                    rw [← hLInv.2.1, h0, hVk0]; decide
                  have hposG : 0 < Nat.gcd aCur bCur := Nat.gcd_pos_of_pos_left bCur haPos
                  omega
                · exact hpos
              have haLtPow : aCur < 2 ^ (64 * na.toNat) := by
                rw [← haVal, ← hnaToNat]; exact limbsVal_take_lt_pow sU na.toNat
              have hUkLtPow : Uk < 2 ^ (64 * na.toNat) := Nat.lt_of_le_of_lt hUkLe haLtPow
              have hVkLtPow : Vk < 2 ^ (64 * na.toNat) :=
                Nat.lt_of_le_of_lt (Nat.le_trans hVkLeUk hUkLe) haLtPow
              have hUkLeMax : limbLenNat Uk ≤ maxn :=
                Nat.le_trans (limbLenNat_mono hUkLe) hnaLe
              have hVkLeMax : limbLenNat Vk ≤ maxn :=
                Nat.le_trans (limbLenNat_mono (Nat.le_of_lt hVkLtB)) hnbLe
              have hAfterLincomb : ∀ (sT0' sT1' : List (BitVec 64)) (m2 : Mem 64),
                  sT0'.length = maxn → sT1'.length = maxn →
                  limbsVal (sT0'.take (limbLenNat Uk)) = Uk →
                  limbsVal (sT1'.take (limbLenNat Vk)) = Vk →
                  (array64 t0 sT0' ⋆ array64 t1 sT1' ⋆ array64 u sU ⋆ array64 v sV ⋆ R) m2 →
                  Jnext (BitVec.ofNat 64 (limbLenNat Uk), BitVec.ofNat 64 (limbLenNat Vk),
                    t0, t1, u, v, ()) m2 := by
                intro sT0' sT1' m2 hsT0' hsT1' hUkTake hVkTake hm2Swap
                apply hJnext
                refine ⟨?_, Uk, Vk, sT0', sT1', sU, sV, hUkPos, hVkLeUk, hLInv.2.1.trans hgcdEq,
                  rfl, rfl, hUkLeMax, hVkLeMax, hsT0', hsT1', hsU, hsV, hUkTake, hVkTake,
                  hPerm.swap_uv_t0t1, hm2Swap⟩
                dsimp [μ]
                rw [bv_toNat_ofNat_lt (gcd_lt64_of_le hVkLeMax hmaxLt),
                  readLimbsVal_eq_of_array64 (xs := sT1')
                    (R := array64 t0 sT0' ⋆ array64 u sU ⋆ array64 v sV ⋆ R)
                    (sep_cast hm2Swap (gcd_sep_pull2 _ _ _ _ _)) (hsT1' ▸ hVkLeMax), hVkTake]
                exact hVkLtB
              cases even
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hOdd := hLInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                refine gcdLincombPair_wp hTrim (nb := nb) (Js := (Jnext, ()))
                  (p1 := v) (n1 := nb) (p2 := u) (n2 := na)
                  (cA := mB) (cB := mA) (cC := mD) (cD := mC)
                  (sP1 := sV) (sP2 := sU) (sT0 := sT0) (sT1 := sT1)
                  (Uk := Uk) (Vk := Vk) (R := R)
                  hnaLe' hnbLeNa (Nat.le_refl _) hsV hsU hsT0 hsT1
                  (by rw [hnaToNat, hnbToNat, haVal, hbVal]; exact hOdd.1)
                  (by rw [hnaToNat, hnbToNat, haVal, hbVal]; exact hOdd.2.1)
                  hUkLtPow hVkLtPow (sep_cast hmL (gcd_sep_swap12 _ _ _ _ _))
                  fun sT0' sT1' m2 h0 h1 hU hV hm2 =>
                    hAfterLincomb sT0' sT1' m2 h0 h1 hU hV
                      (sep_cast hm2 (gcd_sep_rot21_34 _ _ _ _ _))
              · simp only [↓reduceIte]
                have hEv := hLInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
                refine gcdLincombPair_wp hTrim (nb := nb) (Js := (Jnext, ()))
                  (p1 := u) (n1 := na) (p2 := v) (n2 := nb)
                  (cA := mA) (cB := mB) (cC := mC) (cD := mD)
                  (sP1 := sU) (sP2 := sV) (sT0 := sT0) (sT1 := sT1)
                  (Uk := Uk) (Vk := Vk) (R := R)
                  hnaLe' (Nat.le_refl _) hnbLeNa hsU hsV hsT0 hsT1
                  (by rw [hnaToNat, hnbToNat, haVal, hbVal]; exact hEv.1)
                  (by rw [hnaToNat, hnbToNat, haVal, hbVal]; exact hEv.2.1)
                  hUkLtPow hVkLtPow hmL fun sT0' sT1' m2 h0 h1 hU hV hm2 =>
                    hAfterLincomb sT0' sT1' m2 h0 h1 hU hV
                      (sep_cast hm2 (gcd_sep_swap_uv_t0t1 _ _ _ _ _))
        · intro Jleh hJleh
          have h1M : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
          simp only [h1M]
          refine gcdLehmerInner_wp (Js := (Jleh, ())) (u0 := aCur) (v0 := bCur) (S := S)
            hbLeA hextr.2.2.2.1 hextr.2.2.2.2.1 hextr.2.2.2.2.2.1
            hextr.2.2.2.2.2.2.1 hextr.2.2.2.2.2.2.2.1
            hextr.2.2.2.2.2.2.2.2.1 hextr.2.2.2.2.2.2.2.2.2
            (fun uh vh mA mB mC mD even Uk Vk hLInv => hJleh _ mL ⟨rfl, Uk, Vk, hLInv⟩)
      · intro Jext hJext
        refine gcdExtract_wp (t0 := t0) (t1 := t1) (Js := (Jext, ()))
          (sU := sU) (sV := sV) (R := array64 t0 sT0 ⋆ array64 t1 sT1 ⋆ R)
          hnbGe2 hnbLeNa hnaS hnbS htopNe
          (sep_cast hmL (gcd_sep_pair12 _ _ _ _ _)) ?_
        exact hJext _ mL ⟨rfl, rfl, rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
