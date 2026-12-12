/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 1 WP Proofs: `lia_ceildiv_bn` & `lia_dvdtight_bn` (`GrindCheckers.Cutsat.ProofsBnDiv`)

Complete FrameCalc WP soundness proofs (`set_option framecalc.check true`) for Mode 1
(`LcnfC0BigNum`) division and divisibility-tightening rules:
- `lia_ceildiv_bn_wp` (`OP_CEIL_DIV`: Chvátal-Gomory ceiling division `LE`, exact `EQ`, `DVD`)
- `lia_dvdtight_bn_wp` (`OP_DVD_TIGHT`: `dvd_le_tight_mod` constant tightening)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Expression Abbreviations, Config Record & Pure / Frame / Call Helpers -/

public abbrev eJnz0 (x : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opCmp .eq (.var x) (.imm 0)) fun c => Expr.jnz (.var c.fst) eDivRet0 k
public abbrev eJnzNe0 (x : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opCmp .ne (.var x) (.imm 0)) fun c => Expr.jnz (.var c.fst) eDivRet0 k
public abbrev eIdx (p i : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opMul (.imm i) (.imm 8)) fun p1 => Expr.let_ (opAdd (.var p) (.var p1.fst)) fun p2 =>
    k p2.fst
public abbrev eSlotD (facts baseBv : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (opMul (.var baseBv) (.imm 8)) fun p1 =>
  Expr.let_ (opAdd (.var facts) (.var p1.fst)) fun p2 =>
  Expr.let_ (opMul (.imm 1) (.imm 8)) fun p3 =>
  Expr.let_ (opAdd (.var p2.fst) (.var p3.fst)) fun p4 => k p4.fst
public abbrev eSlotV (facts baseBv ssBv v : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eSlotD facts baseBv fun p4 => Expr.let_ (opAdd (.imm 2) (.var v)) fun p5 =>
  Expr.let_ (opMul (.var p5.fst) (.var ssBv)) fun p6 =>
  Expr.let_ (opMul (.var p6.fst) (.imm 8)) fun p7 =>
  Expr.let_ (opAdd (.var p4) (.var p7.fst)) fun p8 => k p8.fst
public abbrev eSlotC (facts baseBv ssBv : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eSlotD facts baseBv fun p4 => Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
    Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun p6 => k p6.fst

public theorem wp_eSlotV {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv ssBv v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64)) m) :
    wp Γ Q X (eSlotV facts baseBv ssBv v k) m := h

private theorem wp_eSlotC {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv ssBv : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64)) m) :
    wp Γ Q X (eSlotC facts baseBv ssBv k) m := h

private theorem wp_eSlotC_tup {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv ssBv : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64, ())) m) :
    wp Γ Q X (eSlotD facts baseBv fun p4 =>
      Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
      Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun oc => k oc) m := h

public theorem wp_eSlotD {Γ : Env} {Q : Post [i64]} {X : XPost} {facts baseBv : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64)) m) :
    wp Γ Q X (eSlotD facts baseBv k) m := h

private abbrev eTmp3 (tmp tsBv : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (opMul (.imm 3) (.var tsBv)) fun p1 =>
  Expr.let_ (opMul (.var p1.fst) (.imm 8)) fun p2 =>
    Expr.let_ (opAdd (.var tmp) (.var p2.fst)) fun p3 => k p3.fst
public abbrev eStoreAt (p : BitVec 64) (i v : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (opMul i (.imm 8)) fun a => Expr.let_ (opAdd (.var p) (.var a.fst)) fun b =>
  Expr.store (t := i64) v (.var b.fst) k
private abbrev eWriteOcCq (ocPtr tmp0 cq cneg o0 : BitVec 64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun pNg => Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
      eStoreAt ocPtr (.imm 1) (.var cq) <| eIdx ocPtr 2#64 fun o2 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (.var o2, .var tmp0, .var cq, ()) fun _ => exitExpr) Blocks.nil)
    fun Jng => Expr.let_ (opCmp .eq (.var cq) (.imm 0)) fun pCq0 =>
      Expr.jnz (.var pCq0.fst) (Expr.jump Jng.fst (.imm 0, ())) (Expr.jump Jng.fst (.var cneg, ()))
public abbrev eAccModPair (acc oneP tP gP remP tmp tmp1 capBv s2 s1 : BitVec 64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_mul_acc"
    (.var acc, .var oneP, .var s2, .var tmp, .var tmp1, .var capBv, ()) fun ok1 => eJnz0 ok1.fst <|
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_mul_acc"
    (.var acc, .var tP, .var s1, .var tmp, .var tmp1, .var capBv, ()) fun ok2 => eJnz0 ok2.fst <|
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_finish_mod"
    (.var acc, .var gP, .var remP, .var tmp, .var tmp1, .var capBv, ()) fun ok3 =>
  eJnz0 ok3.fst exitExpr

public theorem wp_join_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Val [] → Expr Val Cont rs) (entry : Tup Cont [[]] → Expr Val Cont rs)
    (P : Mem 64 → Prop) (hbody : ∀ m', P m' → wp Γ Q X (body ()) m')
    (hentry : ∀ J : Tup Cont [[]], (∀ m', P m' → J.fst () m') → wp Γ Q X (entry J) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  wp_join_tup body entry (fun _ m' => P m') (fun ⟨⟩ m' h => hbody m' h)
    (fun J hJ => hentry J (fun m' h => hJ () m' h))
public theorem wp_loop_tup {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs)
    (entry : Tup Cont [ts] → Expr Val Cont rs) (Inv : Tup Val ts → Mem 64 → Prop)
    (μ : Tup Val ts → Nat)
    (hbody : ∀ xs mL, Inv xs mL → ∀ J : Tup Cont [ts],
      (∀ ys m', Inv ys m' → μ ys < μ xs → J.fst ys m') → wp Γ Q X (body J xs) mL)
    (hentry : ∀ J : Tup Cont [ts], (∀ xs m', Inv xs m' → J.fst xs m') → wp Γ Q X (entry J) m) :
    wp Γ Q X (Expr.group (fun J => Blocks.cons (body J) Blocks.nil) entry) m :=
  wp_while_record_mem id μ Inv (fun J hJ => hentry (J, ()) hJ)
    (fun J xs mL hI hRec => hbody xs mL hI (J, ()) (fun ys m' hI' hlt => hRec ys m' hlt hI'))
public theorem wp_load_array64_at {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p idxBv : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hidx : idxBv.toNat = idx) (hlt : idx < xs.length) (h40 : idx < 2 ^ 40)
    (hm : (array64 p xs ⋆ R) m)
    (hK : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (p + idxBv * (8 : BitVec 64))) k) m := by
  let _ := h40
  have hget : xs[idxBv.toNat]'(by rw [hidx]; exact hlt) = xs.getD idx 0#64 := by
    rw [getElem_eq_idx64 xs (by rw [hidx]; exact hlt) hlt hidx]
    exact (getD0_eq_getElem xs idx hlt).symm
  sym =>
    fsteps
    · ftactic => rw [hget]; exact hK

public structure DivCfg where
  nVars : Nat
  nFacts : Nat
  maxFacts : Nat
  maxLimbs : Nat
  ss : Nat
  fstr : Nat
  cap : Nat
  astr : Nat
  tstr : Nat
  hml1 : 1 ≤ maxLimbs
  hml64 : maxLimbs ≤ 64
  hnv : nVars ≤ 4096
  hmf : maxFacts ≤ 4096
  hss : ss = maxLimbs + 2
  hfstr : fstr = 1 + (nVars + 2) * ss
  hcap : cap = 2 * maxLimbs + 2
  hastr : astr = 2 * (cap + 1)
  htstr : tstr = cap + 2
  hssLe : ss ≤ 66
  hcapLe : cap ≤ 130
  htstrLe : tstr ≤ 132
  hmlTstr : maxLimbs + 2 ≤ tstr
  h2ssLe : 1 + 2 * ss ≤ fstr
  hmfFstr : maxFacts * fstr < 2 ^ 40

private def mkDivCfg (ms : List (BitVec 64)) (hCfg : BnMetaCfg ms) : DivCfg :=
  let ⟨_, hml1, hml64, hnv, hmf, _, _, _, hss, hfstr, hcap, hastr⟩ := hCfg
  let nVars := (ms.getD 0 0#64).toNat; let maxFacts := (ms.getD 2 0#64).toNat
  let maxLimbs := (ms.getD 5 0#64).toNat; let ss := (ms.getD 6 0#64).toNat
  let fstr := (ms.getD 7 0#64).toNat; let cap := (ms.getD 8 0#64).toNat
  have h0 : 2 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
  have h1 : (nVars + 2) * ss ≤ 4098 * 66 :=
    Nat.mul_le_mul (show nVars + 2 ≤ 4098 by omega) (show ss ≤ 66 by omega)
  have hfstrLe : fstr ≤ 270470 := by
    dsimp only [fstr, nVars, ss] at hfstr h1 ⊢; omega
  have h2 : maxFacts * fstr ≤ 4096 * 270470 := Nat.mul_le_mul hmf hfstrLe
  { nVars, nFacts := (ms.getD 1 0#64).toNat, maxFacts, maxLimbs, ss, fstr, cap
    astr := (ms.getD 9 0#64).toNat, tstr := cap + 2, hml1, hml64, hnv, hmf, hss, hfstr, hcap
    hastr, htstr := rfl, hssLe := by omega, hcapLe := by omega, htstrLe := by omega
    hmlTstr := by omega,
    h2ssLe := by dsimp only [fstr, nVars, ss] at hfstr h0 ⊢; omega,
    hmfFstr := by omega }

public theorem exists_divCfg (ms : List (BitVec 64)) (hCfg : BnMetaCfg ms) :
    ∃ c : DivCfg, c.nVars = (ms.getD 0 0#64).toNat ∧ c.nFacts = (ms.getD 1 0#64).toNat ∧
      c.maxFacts = (ms.getD 2 0#64).toNat ∧ c.maxLimbs = (ms.getD 5 0#64).toNat ∧
      c.ss = (ms.getD 6 0#64).toNat ∧ c.fstr = (ms.getD 7 0#64).toNat ∧
      c.cap = (ms.getD 8 0#64).toNat ∧ c.astr = (ms.getD 9 0#64).toNat :=
  ⟨mkDivCfg ms hCfg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem bn_meta_idx (ms : List (BitVec 64)) (h : ms.length = 16) :
    ms[0]'(by omega) = ms.getD 0 0#64 ∧ ms[0 / 8]'(by omega) = ms.getD 0 0#64 ∧
    ms[8 / 8]'(by omega) = ms.getD 1 0#64 ∧ ms[16 / 8]'(by omega) = ms.getD 2 0#64 ∧
    ms[40 / 8]'(by omega) = ms.getD 5 0#64 ∧ ms[48 / 8]'(by omega) = ms.getD 6 0#64 ∧
    ms[56 / 8]'(by omega) = ms.getD 7 0#64 ∧ ms[64 / 8]'(by omega) = ms.getD 8 0#64 ∧
    ms[80 / 8]'(by omega) = ms.getD 10 0#64 :=
  have g : ∀ k (hk : k < 16), ms[k]'(by omega) = ms.getD k 0#64 := fun k hk =>
    (getD0_eq_getElem ms k (by omega)).symm
  ⟨g 0 (by decide), g 0 (by decide), g 1 (by decide), g 2 (by decide), g 5 (by decide),
    g 6 (by decide), g 7 (by decide), g 8 (by decide), g 10 (by decide)⟩
private theorem bn_fact_k_get (fs : List (BitVec 64)) (bBv : BitVec 64) (off : Nat)
    (h0 : (bBv * 8#64).toNat / 8 = off) (hlt : off < fs.length) :
    fs[(bBv * 8#64).toNat / 8]'(by rw [h0]; exact hlt) = fs.getD off 0#64 := by
  simp only [h0, List.getD_eq_getElem?_getD, hlt, List.getElem?_eq_getElem, Option.getD_some]
private theorem trimLenLoop_eq0_of_bv (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ 64)
    (h : BitVec.ofNat 64 (trimLenLoop xs n) = 0#64) : trimLenLoop xs n = 0 := by
  have hle := trimLenLoop_le xs n; have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
public theorem mod_eq0_of_trim0 (xs : List (BitVec 64)) (n a d : Nat) (hn : n ≤ 64)
    (hlen : n ≤ xs.length) (hrV : limbsVal (xs.take n) = a % d)
    (ht0 : BitVec.ofNat 64 (trimLenLoop xs n) = 0#64) : a % d = 0 := by
  have ht := limbLenNat_trimLenLoop hlen
  rw [trimLenLoop_eq0_of_bv xs n hn ht0, hrV] at ht
  cases h : a % d with
  | zero => rfl
  | succ k =>
    have hpos : 0 < limbLenNat (k + 1) := limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)
    rw [h] at ht; omega
private theorem bn_trim_div_props (xs : List (BitVec 64)) (n a d : Nat) (hn : n ≤ 64)
    (hlen : n ≤ xs.length) (hqV : limbsVal (xs.take n) = a / d) :
    let qn := trimLenLoop xs n
    qn ≤ n ∧ (BitVec.ofNat 64 qn).toNat = qn ∧
    limbLenNat (a / d) = qn ∧ limbsVal (xs.take qn) = a / d :=
  have hle := trimLenLoop_le xs n
  ⟨hle, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
   by rw [← hqV]; exact limbLenNat_trimLenLoop hlen,
   by rw [limbsVal_trimLenLoop xs n hlen, hqV]⟩
private theorem list_take_drop_take_eq (xs : List (BitVec 64)) (off1 off2 len : Nat)
    (h12 : off1 + len ≤ off2) (h2 : off2 ≤ xs.length) :
    ((xs.take off2).drop off1).take len = (xs.drop off1).take len := by
  apply List.ext_getElem
  · simp only [List.length_take_of_le h2, List.length_take, List.length_drop]; omega
  · intro _ _ _; simp only [List.getElem_take, List.getElem_drop]
public theorem bn_fact_base_bounds (idxBv fstrBv : BitVec 64) (c : DivCfg) (len : Nat)
    (hfBv : fstrBv.toNat = c.fstr) (hlt : idxBv.toNat < c.maxFacts)
    (hlen : len = c.maxFacts * c.fstr) :
    (idxBv * fstrBv).toNat = idxBv.toNat * c.fstr ∧ idxBv.toNat * c.fstr < 2 ^ 40 ∧
    idxBv.toNat * c.fstr + c.fstr ≤ len :=
  have hm := mul_step_le (k := c.fstr) hlt; have := c.hmfFstr
  ⟨by rw [BitVec.toNat_mul, hfBv, Nat.mod_eq_of_lt (by omega)], by omega, by omega⟩
public theorem bn_disj_fact_slots (i j fstr off ss : Nat) (hne : i ≠ j) (ho : off + ss ≤ fstr) :
    j * fstr + off + ss ≤ i * fstr + off ∨ i * fstr + off + ss ≤ j * fstr + off := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · right; have := mul_step_le (k := fstr) h; omega
  · left; have := mul_step_le (k := fstr) h; omega
public theorem meta_set10_props (ms : List (BitVec 64)) (k : Nat) (hk : k ≤ 2)
    (hmsL : ms.length = 16) (hBnd : (ms.getD 10 0#64).toNat + k < 2 ^ 64) :
    let ms1 := ms.set 10 (ms.getD 10 0#64 + BitVec.ofNat 64 k)
    (∀ j, j < 16 → j ≠ 10 → ms1.getD j 0#64 = ms.getD j 0#64) ∧
    (ms1.getD 10 0#64).toNat = (ms.getD 10 0#64).toNat + k :=
  ⟨fun j hj h10 => getD0_set_ne ms 10 j _ h10,
   by simp only [List.getD_eq_getElem?_getD, List.length_set, hmsL, show 10 < 16 by decide,
        List.getElem?_eq_getElem, Option.getD_some, List.getElem_set_self]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hBnd
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]⟩
private theorem addr_tmp_1 (tmp capBv : BitVec 64) (cap : Nat)
    (hcap : capBv.toNat = cap) (_hcapLe : cap ≤ 130) :
    tmp + (capBv + 2#64) * 8#64 = tmp + BitVec.ofNat 64 (8 * (cap + 2)) := by
  exact addr_mul8 tmp (capBv + 2#64) (cap + 2)
    ((bv64_add_k_toNat capBv 2 (by omega)).trans (by rw [hcap]))
private theorem addr_tmp_k (tmp capBv : BitVec 64) (k cap : Nat)
    (hk : k ≤ 5) (hcap : capBv.toNat = cap) (hcapLe : cap ≤ 130) :
    tmp + (BitVec.ofNat 64 k * (capBv + 2#64)) * 8#64 =
      tmp + BitVec.ofNat 64 (8 * (k * (cap + 2))) := by
  have h1 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (capBv + 2#64).toNat = cap + 2 :=
    (bv64_add_k_toNat capBv 2 (by omega)).trans (by rw [hcap])
  have hm := Nat.mul_le_mul hk (show cap + 2 ≤ 132 by omega)
  have h3 : (BitVec.ofNat 64 k * (capBv + 2#64)).toNat = k * (cap + 2) := by
    rw [BitVec.toNat_mul, h1, h2, Nat.mod_eq_of_lt (by omega)]
  exact addr_mul8 tmp (BitVec.ofNat 64 k * (capBv + 2#64)) (k * (cap + 2)) h3
public theorem addr_slot_v (facts baseBv ssBv v : BitVec 64) (base ss : Nat)
    (hb : baseBv.toNat = base) (hss : ssBv.toNat = ss)
    (_hbLt : base < 2 ^ 40) (hssLt : ss ≤ 66) (hvLt : v.toNat ≤ 4096) :
    facts + baseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64 =
      facts + BitVec.ofNat 64 (8 * (base + 1 + (2 + v.toNat) * ss)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have h2v : (2#64 + v).toNat = 2 + v.toNat := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hm := Nat.mul_le_mul (show 2 + v.toNat ≤ 4098 by omega) hssLt
  have hmul : ((2#64 + v) * ssBv).toNat = (2 + v.toNat) * ss := by
    rw [BitVec.toNat_mul, h2v, hss, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
    hb, hmul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
public theorem addr_slot_c (facts baseBv ssBv : BitVec 64) (base ss : Nat)
    (hb : baseBv.toNat = base) (hss : ssBv.toNat = ss) (_hbLt : base < 2 ^ 40) (_hssLt : ss ≤ 66) :
    facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64 =
      facts + BitVec.ofNat 64 (8 * (base + 1 + ss)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
    hb, hss, show (8#64 : BitVec 64).toNat = 8 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
public theorem addr_slot_d (facts baseBv : BitVec 64) (base : Nat)
    (hb : baseBv.toNat = base) (_hbLt : base < 2 ^ 40) :
    facts + baseBv * 8#64 + 1#64 * 8#64 = facts + BitVec.ofNat 64 (8 * (base + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, hb, show (8#64 : BitVec 64).toNat = 8 from rfl,
    show (1#64 * 8#64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
public theorem bn_slice2_ex (facts ptr1 ptr2 : BitVec 64) (fs : List (BitVec 64))
    (off1 off2 ss : Nat) (h12 : off1 + ss ≤ off2) (h2 : off2 + ss ≤ fs.length)
    (hp1 : ptr1 = facts + BitVec.ofNat 64 (8 * off1))
    (hp2 : ptr2 = facts + BitVec.ofNat 64 (8 * off2)) :
    ∃ G : Mem 64 → Prop, array64 facts fs =
        (array64 ptr1 ((fs.drop off1).take ss) ⋆ array64 ptr2 ((fs.drop off2).take ss) ⋆ G) ∧
      ∀ sl2' : List (BitVec 64), sl2'.length = ss →
        (array64 ptr1 ((fs.drop off1).take ss) ⋆ array64 ptr2 sl2' ⋆ G) =
          array64 facts (fs.take off2 ++ sl2' ++ fs.drop (off2 + ss)) := by
  have ht1 : off1 + ss ≤ (fs.take off2).length := by
    simp only [List.length_take_of_le (show off2 ≤ fs.length by omega)]; omega
  have heq := list_take_drop_take_eq fs off1 off2 ss h12 (by omega)
  refine ⟨array64 facts ((fs.take off2).take off1) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (off1 + ss))) ((fs.take off2).drop (off1 + ss)) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (off2 + ss))) (fs.drop (off2 + ss)), ?_, fun sl2' h => ?_⟩
  · funext m; apply propext; rw [hp1, hp2, array64_slice_out facts fs off2 ss h2,
      array64_slice_out facts (fs.take off2) off1 ss ht1, heq]
    exact ⟨fun h => by framecalc, fun h => by framecalc⟩
  · funext m; apply propext; rw [hp1, hp2, ← array64_slice_in facts fs sl2' off2 ss h2 h,
      array64_slice_out facts (fs.take off2) off1 ss ht1, heq]
    exact ⟨fun h => by framecalc, fun h => by framecalc⟩
public theorem bn_slice2_ne_ex (facts ptr1 ptr2 : BitVec 64) (fs : List (BitVec 64))
    (off1 off2 ss : Nat) (hdisj : off1 + ss ≤ off2 ∨ off2 + ss ≤ off1)
    (h1 : off1 + ss ≤ fs.length) (h2 : off2 + ss ≤ fs.length)
    (hp1 : ptr1 = facts + BitVec.ofNat 64 (8 * off1))
    (hp2 : ptr2 = facts + BitVec.ofNat 64 (8 * off2)) :
    ∃ G : Mem 64 → Prop, array64 facts fs =
      (array64 ptr1 ((fs.drop off1).take ss) ⋆ array64 ptr2 ((fs.drop off2).take ss) ⋆ G) := by
  rcases hdisj with h12 | h21
  · exact let ⟨G, hOut, _⟩ := bn_slice2_ex facts ptr1 ptr2 fs off1 off2 ss h12 h2 hp1 hp2; ⟨G, hOut⟩
  · obtain ⟨G, hOut, _⟩ := bn_slice2_ex facts ptr2 ptr1 fs off2 off1 ss h21 h1 hp2 hp1
    refine ⟨G, ?_⟩; funext m; apply propext; rw [hOut]
    exact ⟨fun h => sep_rot2 h, fun h => sep_rot2 h⟩
public theorem bn_tmp_split6_ptrs (tmp capBv : BitVec 64) (ts : List (BitVec 64)) (cap : Nat)
    (hcap : capBv.toNat = cap) (hcapLe : cap ≤ 130) (hlen : ts.length = 6 * (cap + 2)) :
    ∃ t0 t1 t2 t3 t4 t5 : List (BitVec 64), t0.length = cap + 2 ∧ t1.length = cap + 2 ∧
      t2.length = cap + 2 ∧ t3.length = cap + 2 ∧ t4.length = cap + 2 ∧ t5.length = cap + 2 ∧
      array64 tmp ts = (array64 tmp t0 ⋆ array64 (tmp + (capBv + 2#64) * 8#64) t1 ⋆
        array64 (tmp + (2#64 * (capBv + 2#64)) * 8#64) t2 ⋆
        array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
        array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) t4 ⋆
        array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) t5) := by
  let t := cap + 2; have ak := addr_tmp_k tmp capBv
  refine ⟨ts.take t, (ts.drop t).take t, (ts.drop (2 * t)).take t, (ts.drop (3 * t)).take t,
    (ts.drop (4 * t)).take t, ts.drop (5 * t),
    by simp only [List.length_take]; omega,
    by simp only [List.length_take, List.length_drop]; omega,
    by simp only [List.length_take, List.length_drop]; omega,
    by simp only [List.length_take, List.length_drop]; omega,
    by simp only [List.length_take, List.length_drop]; omega,
    by simp only [List.length_drop]; omega, ?_⟩
  rw [addr_tmp_1 tmp capBv cap hcap hcapLe, ak 2 cap (by decide) hcap hcapLe,
    ak 3 cap (by decide) hcap hcapLe, ak 4 cap (by decide) hcap hcapLe,
    ak 5 cap (by decide) hcap hcapLe]; exact bn_tmp_split6 tmp ts t hlen
public theorem bn_tmp_rejoin6_ptrs (tmp capBv : BitVec 64)
    (a0 a1 a2 a3 a4 a5 : List (BitVec 64)) (cap tsLen : Nat) {F : Mem 64 → Prop} {m : Mem 64}
    (hcap : capBv.toNat = cap) (hcapLe : cap ≤ 130) (htsL : tsLen = 6 * (cap + 2))
    (h0 : a0.length = cap + 2) (h1 : a1.length = cap + 2) (h2 : a2.length = cap + 2)
    (h3 : a3.length = cap + 2) (h4 : a4.length = cap + 2) (h5 : a5.length = cap + 2)
    (hm : (array64 tmp a0 ⋆ array64 (tmp + (capBv + 2#64) * 8#64) a1 ⋆
      array64 (tmp + (2#64 * (capBv + 2#64)) * 8#64) a2 ⋆
      array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) a3 ⋆
      array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) a4 ⋆
      array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) a5 ⋆ F) m) :
    ∃ ts' : List (BitVec 64), ts'.length = tsLen ∧ (array64 tmp ts' ⋆ F) m := by
  have ak := addr_tmp_k tmp capBv
  rw [addr_tmp_1 tmp capBv cap hcap hcapLe, ak 2 cap (by decide) hcap hcapLe,
    ak 3 cap (by decide) hcap hcapLe, ak 4 cap (by decide) hcap hcapLe,
    ak 5 cap (by decide) hcap hcapLe] at hm
  exact ⟨a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5,
    by simp only [List.length_append, h0, h1, h2, h3, h4, h5, htsL]; omega,
    by rw [← bn_tmp_join6 tmp a0 a1 a2 a3 a4 a5 (cap + 2) h0 h1 h2 h3 h4 h5]; framecalc⟩
public theorem bn_slot_slice_wf_dec (fs : List (BitVec 64)) (off maxLimbs ss : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ fs.length) (hwf : sbnSlotWf fs off maxLimbs) :
    let sl := (fs.drop off).take ss
    sl.length = ss ∧ sbnSlotWf sl 0 maxLimbs ∧ decodeSbnAt sl 0 = decodeSbnAt fs off :=
  ⟨by simp only [List.length_take, List.length_drop]; omega,
    sbnSlotWf_slice_of fs off maxLimbs ss hss hb hwf,
   decodeSbnAt_slice fs off maxLimbs ss hss hb hwf.2.2.1⟩
public theorem bn_slot_of_lt_dst (fs0 fsV : List (BitVec 64)) (off maxLimbs ss lim : Nat)
    (hss : ss = maxLimbs + 2) (hb : off + ss ≤ lim) (hlim : lim ≤ fsV.length)
    (hLt : ∀ k, k < lim → fsV.getD k 0#64 = fs0.getD k 0#64) (hwf0 : sbnSlotWf fs0 off maxLimbs) :
    let sl := (fsV.drop off).take ss
    sl.length = ss ∧ sbnSlotWf sl 0 maxLimbs ∧ decodeSbnAt sl 0 = decodeSbnAt fs0 off :=
  have heq : ∀ k, k < maxLimbs + 2 → fsV.getD (off + k) 0#64 = fs0.getD (off + k) 0#64 :=
    fun k hk => hLt (off + k) (by omega)
  have hwfV := sbnSlotWf_of_eq_range fs0 fsV off maxLimbs (by omega) heq hwf0
  have ⟨hl, hw, hd⟩ := bn_slot_slice_wf_dec fsV off maxLimbs ss hss (by omega) hwfV
  ⟨hl, hw, hd.trans (decodeSbnAt_of_eq_range fs0 fsV off maxLimbs (by omega) heq hwf0)⟩
public theorem sbnSlot_zero_dec (xs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf xs 0 maxLimbs) (hz : (xs.getD 1 0#64).toNat = 0) : decodeSbnAt xs 0 = 0 := by
  have h0 := hwf.2.2.2.1 hz
  simp only [decodeSbnAt, Nat.zero_add, h0, hz, ↓reduceIte, List.take_zero, limbsVal]; rfl
private theorem sbn_exact_div_trimmed (aNeg : BitVec 64) (aMag dVal qLen : Nat)
    (_h01 : aNeg = 0#64 ∨ aNeg = 1#64) (hqTrim : limbLenNat (aMag / dVal) = qLen)
    (hrem : aMag % dVal = 0) :
    (if aNeg = 0#64 then Int.ofNat aMag else -Int.ofNat aMag) =
      Int.ofNat dVal * (if (if qLen = 0 then 0#64 else aNeg) = 0#64
        then Int.ofNat (aMag / dVal) else -Int.ofNat (aMag / dVal)) := by
  have hneg : ∀ (b : BitVec 64) (n : Nat),
      (if b = 0#64 then Int.ofNat n else -Int.ofNat n) = signedInt (decide (b ≠ 0#64)) n := by
    intro b n; by_cases h : b = 0#64 <;> simp [signedInt, h]
  rw [hneg, hneg]
  by_cases hq0 : qLen = 0
  · have h0 : aMag / dVal = 0 := by
      cases hq : aMag / dVal with
      | zero => rfl
      | succ k =>
        have hpos : 0 < limbLenNat (k + 1) := limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)
        rw [hq] at hqTrim; omega
    have ha0 : aMag = 0 := by
      have := Nat.div_add_mod aMag dVal; rw [h0, hrem, Nat.mul_zero] at this; omega
    rw [h0, ha0, signedInt_zero_eq, signedInt_zero_eq, Int.mul_zero]
  · simp only [hq0, ↓reduceIte]; exact signedInt_exact_div _ hrem
private theorem sbn_ceil_div_int_add1 (cMag dVal : Nat) (hdPos : 0 < dVal)
    (hremNe : cMag % dVal ≠ 0) :
    Int.ofNat (cMag / dVal + 1) = ceilDivInt (Int.ofNat cMag) (Int.ofNat dVal) :=
  signedInt_ceilDiv_pos_rem hdPos hremNe
private theorem sbn_ceil_div_int_else (cNeg : BitVec 64) (cMag dVal qLen : Nat)
    (hdPos : 0 < dVal) (_h01 : cNeg = 0#64 ∨ cNeg = 1#64) (hqTrim : limbLenNat (cMag / dVal) = qLen)
    (hElse : cNeg = 1#64 ∨ cMag % dVal = 0) :
    (if (if qLen = 0 then 0#64 else cNeg) = 0#64
      then Int.ofNat (cMag / dVal) else -Int.ofNat (cMag / dVal)) =
      ceilDivInt (if cNeg = 0#64 then Int.ofNat cMag else -Int.ofNat cMag) (Int.ofNat dVal) := by
  have hneg : ∀ (b : BitVec 64) (n : Nat),
      (if b = 0#64 then Int.ofNat n else -Int.ofNat n) = signedInt (decide (b ≠ 0#64)) n := by
    intro b n; by_cases h : b = 0#64 <;> simp [signedInt, h]
  rw [hneg, hneg]
  have hEl : decide (cNeg ≠ 0#64) = true ∨ cMag % dVal = 0 :=
    hElse.imp (fun h1 => by simp [h1]) id
  rw [← signedInt_ceilDiv_else _ hdPos hEl]
  by_cases hq0 : qLen = 0
  · have h0 : cMag / dVal = 0 := by
      cases hq : cMag / dVal with
      | zero => rfl
      | succ k =>
        have hpos : 0 < limbLenNat (k + 1) := limbLenNat_pos_iff.mpr (Nat.zero_lt_succ k)
        rw [hq] at hqTrim; omega
    rw [h0, signedInt_zero_eq, signedInt_zero_eq]
  · simp only [hq0, ↓reduceIte]
public theorem sbn_slot_neg_xor1 (tXs : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf tXs 0 maxLimbs) (hpos : 0 < (tXs.getD 1 0#64).toNat) :
    let tXs' := tXs.set 0 (tXs.getD 0 0#64 ^^^ 1#64)
    tXs'.length = tXs.length ∧ sbnSlotWf tXs' 0 maxLimbs ∧
      decodeSbnAt tXs' 0 = -decodeSbnAt tXs 0 := by
  have ⟨hneg01, hlenLe, hblen, _, hnz, hdec⟩ := decodeSbnAt_eq_of_wf tXs maxLimbs hwf
  have h01 : tXs.getD 0 0#64 = 0#64 ∨ tXs.getD 0 0#64 = 1#64 :=
    hneg01.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  let tXs' := tXs.set 0 (tXs.getD 0 0#64 ^^^ 1#64)
  have h0 : tXs'.getD 0 0#64 = tXs.getD 0 0#64 ^^^ 1#64 :=
    getD0_set_self tXs 0 _ (by omega)
  have h1 : tXs'.getD 1 0#64 = tXs.getD 1 0#64 :=
    getD0_set_ne tXs 0 1 _ (by decide)
  have hdrop : tXs'.drop 2 = tXs.drop 2 := by
    cases tXs with
    | nil => simp only [List.length_nil] at hblen; omega
    | cons _ r =>
      cases r with
      | nil => simp only [List.length_cons, List.length_nil] at hblen; omega
      | cons _ _ => rfl
  have hx0 : (0#64 ^^^ 1#64 : BitVec 64).toNat = 1 := by decide
  have hx1 : (1#64 ^^^ 1#64 : BitVec 64).toNat = 0 := by decide
  refine ⟨List.length_set, ⟨by simp only [List.length_set]; omega,
    by rw [h0]; rcases h01 with ha | ha <;> rw [ha] <;> decide,
    by rw [h1]; exact hlenLe, fun hz => by rw [h1] at hz; omega, fun hp => by
      rw [h1] at hp ⊢
      have hg : tXs'.getD (0 + 2 + (tXs.getD 1 0#64).toNat - 1) 0#64 =
          tXs.getD (0 + 2 + (tXs.getD 1 0#64).toNat - 1) 0#64 := by
        let idx := 0 + 2 + (tXs.getD 1 0#64).toNat - 1
        let v0 := tXs.getD 0 0#64 ^^^ 1#64
        have hlt : idx < tXs.length := by omega
        have hne : 0 ≠ idx := by omega
        change (tXs.set 0 v0).getD idx 0#64 = tXs.getD idx 0#64
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_set]; exact hlt),
          List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some,
          List.getElem_set_ne hne]
      rw [hg]; exact hnz hp⟩,
    by rw [hdec]; unfold decodeSbnAt; dsimp only; rw [Nat.zero_add, h0, h1, hdrop]
       rcases h01 with ha | ha
       · rw [ha, hx0, show (0#64 : BitVec 64).toNat = 0 by rfl]
         simp only [Nat.one_ne_zero, ↓reduceIte]
       · rw [ha, hx1, show (1#64 : BitVec 64).toNat = 1 by rfl]
         simp only [Nat.one_ne_zero, ↓reduceIte, Int.neg_neg]⟩
public theorem accBn_zero_write (as : List (BitVec 64)) (cap : Nat)
    (hlen : 2 * (cap + 1) ≤ as.length) :
    let as' := (as.set 0 0#64).set (cap + 1) 0#64
    as'.length = as.length ∧ accBnWf as' 0 cap ∧ accBnVal as' 0 cap = 0 := by
  let as' := (as.set 0 0#64).set (cap + 1) 0#64
  have h0 : as'.getD 0 0#64 = 0#64 := by
    rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ (by omega)]
  have hc : as'.getD (0 + cap + 1) 0#64 = 0#64 := by
    rw [Nat.zero_add]
    exact getD0_set_self (as.set 0 0#64) (cap + 1) 0#64 (by rw [List.length_set]; omega)
  refine ⟨by rw [List.length_set, List.length_set],
    ⟨by rw [List.length_set, List.length_set]; omega, ?_, ?_⟩, ?_⟩
  · change (as'.getD 0 0#64).toNat ≤ cap; rw [h0]; exact Nat.zero_le _
  · change (as'.getD (0 + cap + 1) 0#64).toNat ≤ cap; rw [hc]; exact Nat.zero_le _
  · change accBnVal as' 0 cap = 0; unfold accBnVal; rw [h0, hc]; rfl
public theorem bnFact_pres_of_lt_dst (c : DivCfg) (fs fs' : List (BitVec 64))
    (hlen : fs'.length = fs.length) (hbnd : c.nFacts * c.fstr ≤ fs.length)
    (heq : ∀ k, k < c.nFacts * c.fstr → fs'.getD k 0#64 = fs.getD k 0#64)
    (hwf : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i) :
    (∀ i, i < c.nFacts → decodeBnFact fs' c.nVars c.ss c.fstr i =
      decodeBnFact fs c.nVars c.ss c.fstr i) ∧
    (∀ i, i < c.nFacts → bnFactSlotsWf fs' c.nVars c.maxLimbs c.ss c.fstr i) :=
  have hreg : ∀ i, i < c.nFacts → (i + 1) * c.fstr ≤ fs'.length ∧
      ∀ k, k < c.fstr → fs'.getD (i * c.fstr + k) 0#64 = fs.getD (i * c.fstr + k) 0#64 :=
    fun i hi => by
      have hm := mul_step_le (k := c.fstr) hi
      have hs : (i + 1) * c.fstr = i * c.fstr + c.fstr := by rw [Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, fun k hk => heq (i * c.fstr + k) (by omega)⟩
  ⟨fun i hi => decodeBnFact_of_eq_region fs fs' c.nVars c.maxLimbs c.ss c.fstr i c.hss c.hfstr
      (hreg i hi).1 (hreg i hi).2 (hwf i hi),
   fun i hi => bnFactSlotsWf_of_eq_region fs fs' c.nVars c.maxLimbs c.ss c.fstr i c.hss c.hfstr
      (hreg i hi).1 (hreg i hi).2 (hwf i hi)⟩
public theorem bnFact_set_kind_div0 (c : DivCfg) (fsV : List (BitVec 64)) (kBv : BitVec 64)
    (hbnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length) :
    let b := c.nFacts * c.fstr; let fs1 := ((fsV.set b kBv).set (b + 1) 0#64).set (b + 2) 0#64
    fs1.length = fsV.length ∧ (∀ k, k < b → fs1.getD k 0#64 = fsV.getD k 0#64) ∧
    (∀ k, b + 3 ≤ k → fs1.getD k 0#64 = fsV.getD k 0#64) ∧
    fs1.getD b 0#64 = kBv ∧ sbnSlotWf fs1 (b + 1) c.maxLimbs := by
  let b := c.nFacts * c.fstr; let fs1 := ((fsV.set b kBv).set (b + 1) 0#64).set (b + 2) 0#64
  have := c.hml1; have := c.hss; have := c.h2ssLe
  have h1 : fs1.getD (b + 1) 0#64 = 0#64 := by
    rw [getD0_set_ne _ _ _ _ (by omega),
      getD0_set_self _ _ _ (by simp only [List.length_set]; omega)]
  have h2 : fs1.getD (b + 1 + 1) 0#64 = 0#64 :=
    getD0_set_self _ _ _ (by simp only [List.length_set]; omega)
  have h0 : fs1.getD b 0#64 = kBv := by
    have hlt : b < fsV.length := by omega
    rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega), getD0_set_self _ _ _ hlt]
  have hne : ∀ k, k < b ∨ b + 3 ≤ k → fs1.getD k 0#64 = fsV.getD k 0#64 := fun k hk => by
    rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
      getD0_set_ne _ _ _ _ (by omega)]
  have hdivWf : sbnSlotWf fs1 (b + 1) c.maxLimbs :=
    ⟨by simp only [fs1, List.length_set]; omega, Or.inl (by rw [h1]; rfl),
     by rw [h2]; exact Nat.zero_le _, fun _ => by rw [h1]; rfl,
     fun hp => absurd (h2 ▸ hp) (by decide)⟩
  refine ⟨by simp only [List.length_set], fun k hk => hne k (Or.inl hk),
    fun k hk => hne k (Or.inr hk), h0, hdivWf⟩
private theorem bn_splice_cons_div (fsV odiv : List (BitVec 64)) (kBv : BitVec 64)
    (off maxLimbs ss : Nat) (hss : ss = maxLimbs + 2) (hb : off + (1 + ss) ≤ fsV.length)
    (hoL : odiv.length = ss) (hwf : sbnSlotWf odiv 0 maxLimbs) :
    let fs1 := fsV.take off ++ (kBv :: odiv) ++ fsV.drop (off + (1 + ss))
    fs1.length = fsV.length ∧ fs1.getD off 0#64 = kBv ∧
    sbnSlotWf fs1 (off + 1) maxLimbs ∧ decodeSbnAt fs1 (off + 1) = decodeSbnAt odiv 0 := by
  intro fs1; let ws := fsV.set off kBv
  have hsp : fs1 = ws.take (off + 1) ++ odiv ++ ws.drop (off + 1 + ss) := by
    have htk : ws.take (off + 1) = fsV.take off ++ [kBv] := by
      apply List.ext_getElem
      · simp only [ws, List.length_take, List.length_set, List.length_append, List.length_cons,
          List.length_nil]; omega
      · intro k hk1 _
        have hkl : k < off + 1 := by simp only [ws, List.length_take, List.length_set] at hk1; omega
        rw [List.getElem_take]; by_cases hlt : k < off
        · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take,
            List.getElem_set_ne (by omega)]
        · have hkEq : k = off := by omega
          subst hkEq; rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
          simp only [ws, List.getElem_set_self,
            List.length_take_of_le (show k ≤ fsV.length by omega),
            Nat.sub_self, List.getElem_cons_zero]
    have hdr : ws.drop (off + 1 + ss) = fsV.drop (off + (1 + ss)) := by
      apply List.ext_getElem; · simp only [ws, List.length_drop, List.length_set]; omega
      · intro k _ _; simp only [ws, List.getElem_drop,
          List.getElem_set_ne (show off ≠ off + 1 + ss + k by omega)]; congr 1; omega
    dsimp only [fs1]; rw [htk, hdr]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hget0 : fs1.getD off 0#64 = kBv :=
    list_splice_getD_mid fsV (kBv :: odiv) off (1 + ss) 0 hb
      (by simp only [List.length_cons, hoL]; omega) (by omega)
  exact ⟨list_splice_length fsV (kBv :: odiv) off (1 + ss) hb
      (by simp only [List.length_cons, hoL]; omega),
    hget0,
    (by rw [hsp]; exact sbnSlotWf_splice_self ws odiv _ maxLimbs ss hss
          (by simp only [ws, List.length_set]; omega) hoL hwf),
    (by rw [hsp]; exact decodeSbnAt_splice_self ws odiv _ maxLimbs ss hss
          (by simp only [ws, List.length_set]; omega) hoL hwf)⟩
private theorem ceildiv_splice_gen (c : DivCfg) (fs0 fs1 ocSl' : List (BitVec 64))
    (kBv : BitVec 64) (srcId dVal : Nat) (hfs1L : fs1.length = fs0.length)
    (hdbBnd : c.nFacts * c.fstr + c.fstr ≤ fs1.length)
    (hLt1 : ∀ k, k < c.nFacts * c.fstr → fs1.getD k 0#64 = fs0.getD k 0#64)
    (hK1 : fs1.getD (c.nFacts * c.fstr) 0#64 = kBv)
    (hDiv1 : sbnSlotWf fs1 (c.nFacts * c.fstr + 1) c.maxLimbs)
    (hV1 : ∀ u, u < c.nVars → sbnSlotWf fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
    (hocL : ocSl'.length = c.ss) (hocWf : sbnSlotWf ocSl' 0 c.maxLimbs) :
    let ocOff := c.nFacts * c.fstr + 1 + c.ss
    let fsE := fs1.take ocOff ++ ocSl' ++ fs1.drop (ocOff + c.ss)
    fsE.length = fs0.length ∧ (∀ k, k < c.nFacts * c.fstr → fsE.getD k 0#64 = fs0.getD k 0#64) ∧
    fsE.getD (c.nFacts * c.fstr) 0#64 = kBv ∧ bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr
      c.nFacts ∧ decodeSbnAt fsE (c.nFacts * c.fstr + 1) = decodeSbnAt fs1 (c.nFacts * c.fstr + 1) ∧
    decodeSbnAt fsE ocOff = decodeSbnAt ocSl' 0 ∧
    (∀ u, u < c.nVars → decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
      Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) := by
  let ocOff := c.nFacts * c.fstr + 1 + c.ss; have := c.hss; have := c.h2ssLe
  have hocBnd : ocOff + c.ss ≤ fs1.length := by omega
  let fsE := fs1.take ocOff ++ ocSl' ++ fs1.drop (ocOff + c.ss)
  have hEC : ∀ u, u < c.nVars → sbnSlotWf fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) := fun u hu => by
    have ⟨hwu, hdu⟩ := hV1 u hu; have := Nat.mul_le_mul_right c.ss (show 2 ≤ 2 + u by omega)
    exact ⟨sbnSlotWf_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL
        (Or.inr (by omega)) hwu,
      by rw [decodeSbnAt_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL
        (Or.inr (by omega)) hwu]; exact hdu⟩
  have hWfE : bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr c.nFacts := by
    intro k hk
    match k with
    | 0 =>
      simp only [Nat.zero_mul, Nat.add_zero]
      exact sbnSlotWf_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL
        (Or.inl (by omega)) hDiv1
    | 1 =>
      simp only [Nat.one_mul]
      exact sbnSlotWf_splice_self fs1 ocSl' ocOff c.maxLimbs c.ss c.hss hocBnd hocL hocWf
    | u + 2 =>
      rw [show u + 2 = 2 + u by omega]; exact (hEC u (by omega)).1
  refine ⟨by rw [list_splice_length fs1 ocSl' ocOff c.ss hocBnd hocL, hfs1L], fun k hk => by
      rw [list_splice_getD_lt fs1 ocSl' ocOff c.ss k hocBnd (by omega)]; exact hLt1 k hk,
    by rw [list_splice_getD_lt fs1 ocSl' ocOff c.ss _ hocBnd (by omega)]; exact hK1,
    hWfE,
    decodeSbnAt_splice_disjoint fs1 ocSl' ocOff c.ss _ c.maxLimbs hocBnd hocL (Or.inl (by omega))
      hDiv1, decodeSbnAt_splice_self fs1 ocSl' ocOff c.maxLimbs c.ss c.hss hocBnd hocL hocWf,
    fun u hu => (hEC u hu).2⟩
private theorem ceildiv_set_hdr_v (c : DivCfg) (fs0 fsV : List (BitVec 64)) (kBv : BitVec 64)
    (srcId dVal : Nat) (hfsVL : fsV.length = fs0.length)
    (hdbBnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hDoneV : ∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) :
    let b := c.nFacts * c.fstr; let fs3 := ((fsV.set b kBv).set (b + 1) 0#64).set (b + 2) 0#64
    fs3.length = fs0.length ∧ (∀ k, k < b → fs3.getD k 0#64 = fs0.getD k 0#64) ∧
    fs3.getD b 0#64 = kBv ∧ sbnSlotWf fs3 (b + 1) c.maxLimbs ∧
    (∀ u, u < c.nVars → sbnSlotWf fs3 (b + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fs3 (b + 1 + (2 + u) * c.ss)) := by
  have ⟨h3L, h3Lt, h3Ge, h3K, h3Div⟩ := bnFact_set_kind_div0 c fsV kBv hdbBnd
  refine ⟨by omega, fun k hk => (h3Lt k hk).trans (hLtV k hk), h3K, h3Div, fun u hu => ?_⟩
  have ⟨hw, hd⟩ := hDoneV u hu; have := Nat.mul_le_mul_right c.ss (show 2 ≤ 2 + u by omega)
  have := c.hss; have := c.hml1
  exact ⟨sbnSlotWf_of_eq_range fsV _ _ c.maxLimbs (by have := hw.1; omega)
      (fun k _ => h3Ge _ (by omega)) hw,
    by rw [decodeSbnAt_of_eq_range fsV _ _ c.maxLimbs (by have := hw.1; omega)
      (fun k _ => h3Ge _ (by omega)) hw]; exact hd⟩
public theorem bn_trim_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) {buf n : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hn : n.toNat ≤ xs.length) (hm : (array64 buf xs ⋆ R) m)
    (hK : wp Γ Q X (k (BitVec.ofNat 64 (trimLenLoop xs n.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (.var buf, .var n, ()) k) m := by
  apply wp_call_of_spec; apply hTrim; exact ⟨xs, R, hn, hm, hK⟩
public theorem bn_divmod_slots_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) {aPtr bPtr qPtr rPtr an bn : BitVec 64}
    {aSl bSl qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]} (hanPos : 0 < an.toNat) (hbnPos : 0 < bn.toNat)
    (haLen : 2 + an.toNat ≤ aSl.length) (hbLen : 2 + bn.toNat ≤ bSl.length)
    (hqLen : an.toNat ≤ qXs.length) (hrLen : bn.toNat ≤ rXs.length)
    (hbMsb : (bSl.drop 2)[bn.toNat - 1]! ≠ 0#64)
    (hm : (array64 aPtr aSl ⋆ array64 bPtr bSl ⋆ array64 qPtr qXs ⋆ array64 rPtr rXs ⋆ R) m)
    (hK : ∀ (qXs' rXs' : List (BitVec 64)) (m' : Mem 64), qXs'.length = qXs.length →
      rXs'.length = rXs.length → limbsVal (qXs'.take an.toNat) =
        limbsVal ((aSl.drop 2).take an.toNat) / limbsVal ((bSl.drop 2).take bn.toNat) →
      limbsVal (rXs'.take bn.toNat) =
        limbsVal ((aSl.drop 2).take an.toNat) % limbsVal ((bSl.drop 2).take bn.toNat) →
      (array64 aPtr aSl ⋆ array64 bPtr bSl ⋆ array64 qPtr qXs' ⋆ array64 rPtr rXs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (.var (aPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var an,
       .var (bPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var bn,
       .var qPtr, .var rPtr, ()) k) m := by
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  apply wp_call_of_spec; apply hDivMod
  dsimp only [bnDivModSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨aSl.drop 2, bSl.drop 2, qXs, rXs,
    array64 aPtr (aSl.take 2) ⋆ array64 bPtr (bSl.take 2) ⋆ R,
    hanPos, hbnPos, by simp only [List.length_drop]; omega,
    by simp only [List.length_drop]; omega, hqLen, hrLen, hbMsb, by
      rw [sbnSlot_split2 aPtr aSl (by omega), sbnSlot_split2 bPtr bSl (by omega)] at hm
      rw [h16]; exact sep_cast hm (by ac_rfl), fun qXs' rXs' m' hq' hr' hqV hrV hm' =>
      hK qXs' rXs' m' hq' hr' hqV hrV
        (by rw [sbnSlot_split2 aPtr aSl (by omega), sbnSlot_split2 bPtr bSl (by omega)]
            rw [h16] at hm'; exact sep_cast hm' (by ac_rfl))⟩
public theorem bn_copy_into_slot_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {dstPtr srcPtr ng ln : BitVec 64}
    {body srcXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]} (hdLen : ln.toNat ≤ body.length)
    (hsLen : ln.toNat ≤ srcXs.length)
    (hm : (array64 dstPtr (ng :: ln :: body) ⋆ array64 srcPtr srcXs ⋆ R) m)
    (hK : ∀ m', (array64 dstPtr (ng :: ln :: (srcXs.take ln.toNat ++ body.drop ln.toNat)) ⋆
      array64 srcPtr srcXs ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
      (.var (dstPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var srcPtr, .var ln, ()) k) m := by
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  apply wp_call_of_spec; apply hCopy
  dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨body, srcXs, array64 dstPtr [ng, ln] ⋆ R, hdLen, hsLen, by
      rw [← sbnSlot_join2 dstPtr ng ln body] at hm; rw [h16]; exact sep_cast hm (by ac_rfl),
    fun m' hm' => hK m' (by
      rw [← sbnSlot_join2 dstPtr ng ln _]; rw [h16] at hm'; exact sep_cast hm' (by ac_rfl))⟩
public theorem bn_copy_slot_to_slot_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {dstPtr srcPtr ng ln : BitVec 64}
    {body srcSl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]} (hdLen : ln.toNat ≤ body.length)
    (hsLen : 2 + ln.toNat ≤ srcSl.length)
    (hm : (array64 dstPtr (ng :: ln :: body) ⋆ array64 srcPtr srcSl ⋆ R) m)
    (hK : ∀ m', (array64 dstPtr (ng :: ln :: ((srcSl.drop 2).take ln.toNat ++ body.drop ln.toNat)) ⋆
      array64 srcPtr srcSl ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
      (.var (dstPtr + (2 : BitVec 64) * (8 : BitVec 64)),
       .var (srcPtr + (2 : BitVec 64) * (8 : BitVec 64)), .var ln, ()) k) m := by
  have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  refine bn_copy_into_slot_wp hCopy hdLen (by simp only [List.length_drop]; omega) (by
      rw [sbnSlot_split2 srcPtr srcSl (by omega)] at hm; rw [h16]; exact sep_cast hm (by ac_rfl) :
      (array64 dstPtr (ng :: ln :: body) ⋆ array64 (srcPtr + (2 : BitVec 64) * (8 : BitVec 64))
        (srcSl.drop 2) ⋆ (array64 srcPtr (srcSl.take 2) ⋆ R)) m) fun m' hm' => hK m' (by
    rw [sbnSlot_split2 srcPtr srcSl (by omega)]; rw [h16] at hm'; exact sep_cast hm' (by ac_rfl))

private theorem div_sep_vs_0 {O A T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (O ⋆ (T0 ⋆ (T1 ⋆ (D ⋆ R))))) m) : (A ⋆ O ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vs_div {A O T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m) : (A ⋆ D ⋆ T0 ⋆ T1 ⋆ (O ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vs_t1 {A D T0 T1 O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ D ⋆ T0 ⋆ T1 ⋆ (O ⋆ R)) m) : (T1 ⋆ (A ⋆ D ⋆ T0 ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vs_fail {A D T0 T1 O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ D ⋆ T0 ⋆ T1 ⋆ (O ⋆ R)) m) : (A ⋆ O ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vs_t0 {A D T0 T1 O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ D ⋆ T0 ⋆ T1 ⋆ (O ⋆ R)) m) : (T0 ⋆ (A ⋆ D ⋆ T1 ⋆ O ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vs_cp {A D T0 T1 O R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (D ⋆ (T0 ⋆ (T1 ⋆ (O ⋆ R))))) m) : (O ⋆ T0 ⋆ (A ⋆ D ⋆ T1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vs_done {O T0 A D T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (O ⋆ T0 ⋆ (A ⋆ D ⋆ T1 ⋆ R)) m) : (A ⋆ O ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vl_in {A O Gf T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ O ⋆ Gf) ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m) : (A ⋆ O ⋆ T0 ⋆ T1 ⋆ D ⋆ Gf ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vl_fail {A O T0 T1 D Gf R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ T0 ⋆ T1 ⋆ D ⋆ (Gf ⋆ R)) m) : ((A ⋆ O ⋆ Gf) ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_vl_done {A O T0 T1 D Gf R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ T0 ⋆ T1 ⋆ D ⋆ (Gf ⋆ R)) m) : ((A ⋆ O ⋆ Gf) ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_sd {F Gsd T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((F ⋆ Gsd) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m) : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ Gsd ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_div {SD T0 T1 D T3 Gsd R : Mem 64 → Prop} {m : Mem 64}
    (h : (SD ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ Gsd ⋆ R) m) : (SD ⋆ D ⋆ T1 ⋆ T3 ⋆ (T0 ⋆ Gsd ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_sdback {SD D T1 T3 T0 Gsd R : Mem 64 → Prop} {m : Mem 64}
    (h : (SD ⋆ D ⋆ T1 ⋆ T3 ⋆ (T0 ⋆ Gsd ⋆ R)) m) : ((SD ⋆ Gsd) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_tr3 {F T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m) : (T3 ⋆ (F ⋆ T0 ⋆ T1 ⋆ D ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_tr1 {F T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m) : (T1 ⋆ (F ⋆ T0 ⋆ D ⋆ T3 ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_hdr {F G T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((F ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m) : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ G ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_hdrf {P T0 T1 D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ G ⋆ R) m) : ((P ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_cp {P1 P2 T0 T1 D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2) ⋆ (T0 ⋆ (T1 ⋆ (D ⋆ (T3 ⋆ (G ⋆ R)))))) m) :
    (P2 ⋆ T1 ⋆ (P1 ⋆ T0 ⋆ D ⋆ T3 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_oc {P2 P1 T0 T1 D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ T1 ⋆ (P1 ⋆ T0 ⋆ D ⋆ T3 ⋆ G ⋆ R)) m) :
    (((P1 ⋆ P2) ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_oc2 {OC G T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((OC ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m) :
    (OC ⋆ T0 ⋆ (T1 ⋆ D ⋆ T3 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_k2_done {OC T0 T1 D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ T0 ⋆ (T1 ⋆ D ⋆ T3 ⋆ G ⋆ R)) m) :
    ((OC ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_cd_in {CS G D T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((CS ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m) : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ (G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_cd_back {CS D T0 T1 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ G ⋆ R) m) : ((CS ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_cd_tr0 {CS D T0 T1 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ (G ⋆ R)) m) : (T0 ⋆ (CS ⋆ D ⋆ T1 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_cd_tr1 {CS D T0 T1 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ (G ⋆ R)) m) : (T1 ⋆ (CS ⋆ D ⋆ T0 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_cd_out {CS D T0 T1 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ (G ⋆ R)) m) : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ G ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_cd_zero {CS D T0 T1 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ (G ⋆ R)) m) : (CS ⋆ D ⋆ T0 ⋆ T1 ⋆ G ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_ok {M F T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (F ⋆ (T0 ⋆ (T1 ⋆ (D ⋆ (T3 ⋆ R)))))) m) : (M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_oc {OC G T0 T1 M D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (OC ⋆ G ⋆ (T0 ⋆ (T1 ⋆ (D ⋆ (T3 ⋆ R)))))) m) :
    (OC ⋆ T0 ⋆ T1 ⋆ (M ⋆ D ⋆ T3 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_done {OC T0 T1 M D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ T0 ⋆ T1 ⋆ M ⋆ D ⋆ T3 ⋆ G ⋆ R) m) :
    (M ⋆ (OC ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_cq {OC T0 T1 M D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ T0 ⋆ T1 ⋆ (M ⋆ D ⋆ T3 ⋆ G ⋆ R)) m) :
    (OC ⋆ T0 ⋆ (T1 ⋆ (M ⋆ D ⋆ T3 ⋆ G ⋆ R))) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_cq_out {OC T0 T1 M D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ T0 ⋆ (T1 ⋆ (M ⋆ D ⋆ T3 ⋆ G ⋆ R))) m) :
    (OC ⋆ T0 ⋆ T1 ⋆ M ⋆ D ⋆ T3 ⋆ G ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_add {OC M D T3 G T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ T0 ⋆ T1 ⋆ (M ⋆ D ⋆ T3 ⋆ G ⋆ R)) m) :
    (T0 ⋆ T1 ⋆ (OC ⋆ M ⋆ D ⋆ T3 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_addf {T1 T0 OC M D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ T1 ⋆ (OC ⋆ M ⋆ D ⋆ T3 ⋆ G ⋆ R)) m) :
    (M ⋆ (OC ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_addcp {OC T1 T0 M D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ (T1 ⋆ (OC ⋆ (M ⋆ (D ⋆ (T3 ⋆ (G ⋆ R))))))) m) :
    (OC ⋆ T1 ⋆ (T0 ⋆ M ⋆ D ⋆ T3 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_addok {OC T1 T0 M D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ T1 ⋆ (T0 ⋆ M ⋆ D ⋆ T3 ⋆ G ⋆ R)) m) :
    (OC ⋆ T0 ⋆ T1 ⋆ M ⋆ D ⋆ T3 ⋆ G ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_k1oc {OC G T0 M T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (OC ⋆ G ⋆ (T0 ⋆ (T1 ⋆ (D ⋆ (T3 ⋆ R)))))) m) :
    (OC ⋆ T0 ⋆ (M ⋆ T1 ⋆ D ⋆ T3 ⋆ G ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_k1done {OC T0 M T1 D T3 G R : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ T0 ⋆ (M ⋆ T1 ⋆ D ⋆ T3 ⋆ G ⋆ R)) m) :
    (M ⋆ (OC ⋆ G) ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_k2in {M F T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m) :
    (F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ (M ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_dp_k2back {F T0 T1 D T3 M R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ (M ⋆ R)) m) :
    (M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_wp_vl {M F T0 T1 D T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m) :
    (F ⋆ T0 ⋆ T1 ⋆ D ⋆ (M ⋆ T3 ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_wp_vl_back {F T0 T1 D M T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ (M ⋆ T3 ⋆ R)) m) :
    (M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_wp_fail1 {C M F T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (T ⋆ R)))) m) : (C ⋆ M ⋆ F ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_wp_rejoin {M F T0 T1 D T3 C T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ (C ⋆ (T4 ⋆ T5 ⋆ R))) m) :
    (T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_wp_rejoin_out {T C M F R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (C ⋆ M ⋆ F ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_wp_read {C M T0 T1 D T3 F T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ T4 ⋆ T5 ⋆ R)))) m) :
    (C ⋆ M ⋆ D ⋆ (F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T4 ⋆ T5 ⋆ R))) m :=
  sep_cast h (by ac_rfl)
private theorem div_sep_wp_read_out {C M D F T0 T1 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ D ⋆ (F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T4 ⋆ T5 ⋆ R))) m) :
    (M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ T3 ⋆ (C ⋆ (T4 ⋆ T5 ⋆ R))) m :=
  sep_cast h (by ac_rfl)


/-! ## 2. `lia_ceildiv_bn` Helpers & `lia_ceildiv_bn_wp` -/

private theorem lia_ceildiv_bn_write_oc_cq {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {ocPtr tmp0 cq cneg o0 : BitVec 64}
    {ocSl t0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {maxLimbs : Nat}
    {exitExpr : Expr Val Cont [i64]}
    (ho0 : o0 = ocPtr + (0 : BitVec 64) * (8 : BitVec 64)) (hmlLe : maxLimbs ≤ 64)
    (hcqLe : cq.toNat ≤ maxLimbs) (hocL : 2 + maxLimbs ≤ ocSl.length) (ht0L : cq.toNat ≤ t0.length)
    (hcneg01 : cneg = 0#64 ∨ cneg = 1#64)
    (htrim : limbLenNat (limbsVal (t0.take cq.toNat)) = cq.toNat)
    (hm : (array64 ocPtr ocSl ⋆ array64 tmp0 t0 ⋆ R) m)
    (hK : ∀ (ocSl' : List (BitVec 64)) (m' : Mem 64), ocSl'.length = ocSl.length →
      sbnSlotWf ocSl' 0 maxLimbs → decodeSbnAt ocSl' 0 = (if (if cq.toNat = 0 then 0#64 else cneg)
        = 0#64 then Int.ofNat (limbsVal (t0.take cq.toNat))
        else -Int.ofNat (limbsVal (t0.take cq.toNat))) →
      (array64 ocPtr ocSl' ⋆ array64 tmp0 t0 ⋆ R) m' → wp Γ Q X exitExpr m') :
    wp Γ Q X (eWriteOcCq ocPtr tmp0 cq cneg o0 exitExpr) m := by
  rw [ho0]; unfold eWriteOcCq
  refine wp_join_tup _ _ (fun ⟨ng, ()⟩ m1 => m1 = m ∧ ng = if cq = 0#64 then 0#64 else cneg) ?_ ?_
  · rintro ⟨ng, ⟨⟩⟩ m1 ⟨rfl, hng⟩
    sym => fsteps; ftactic =>
    rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
    have ho2Eq : o2 = ng :: cq :: ocSl.drop 2 := by
      rw [o2Eq, o1Eq]; exact list_set01_eq ocSl ng cq (by omega)
    rw [ho2Eq] at hm2; clear hm1 hm
    refine bn_copy_into_slot_wp (body := ocSl.drop 2) hCopy
      (by rw [List.length_drop]; wnf_omega) ht0L
      (sep_assoc_l3 hm2) fun m3 hm3 => ?_
    have hng01 : ng = 0#64 ∨ ng = 1#64 := by
      by_cases h : cq = 0#64
      · exact Or.inl (by rw [hng]; simp only [h, ↓reduceIte])
      · rw [hng]; simp only [h, ↓reduceIte]; exact hcneg01
    have hngEq : ng = if cq.toNat = 0 then 0#64 else cneg := by
      rw [hng]; by_cases h : cq = 0#64
      · subst h; rfl
      · have hne : cq.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
        simp only [h, hne, ↓reduceIte]
    have ⟨hwf, hdec⟩ := sbnSlotWf_of_trimmed_copy ng t0 (ocSl.drop 2) maxLimbs cq.toNat hmlLe hcqLe
      ht0L (by rw [List.length_drop]; wnf_omega) hng01
      (fun hz => by rw [hngEq]; simp only [hz, ↓reduceIte]) htrim
    rw [bv64_ofNat_toNat cq] at hwf hdec
    have hdec' : decodeSbnAt (ng :: cq :: (t0.take cq.toNat ++ (ocSl.drop 2).drop cq.toNat)) 0 =
        if (if cq.toNat = 0 then 0#64 else cneg) = 0#64 then Int.ofNat (limbsVal (t0.take cq.toNat))
        else -Int.ofNat (limbsVal (t0.take cq.toNat)) := by
      rw [hdec, hngEq]
    exact hK _ m3 (by simp only [List.length_cons, List.length_append,
      List.length_take_of_le ht0L, List.length_drop]; wnf_omega) hwf hdec' hm3
  · intro Jng hJng; sym =>
      fsteps
      · ftactic => exact hJng (0#64, ()) m ⟨rfl, by simp only [show cq = 0#64 from hc, ↓reduceIte]⟩
      · ftactic => exact hJng (cneg, ()) m ⟨rfl, by simp only [show cq ≠ 0#64 from hc, ↓reduceIte]⟩

private theorem lia_ceildiv_bn_v_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {asP osP tmp0 tmp1 dSlot dnBv v : BitVec 64}
    {aSl oSl t0V t1V dXs : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {dVal : Nat} {Jv : Cont [i64]}
    (haSlL : aSl.length = c.ss) (hoSlL : oSl.length = c.ss)
    (ht0VL : t0V.length = c.tstr) (ht1VL : t1V.length = c.tstr) (hdL : dXs.length = c.tstr)
    (_hdnBv : dnBv = dXs.getD 1 0#64) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (haSlWf : sbnSlotWf aSl 0 c.maxLimbs)
    (hmSl : (array64 asP aSl ⋆ array64 osP oSl ⋆ array64 tmp0 t0V ⋆
      array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ R) mV)
    (hFail : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = c.tstr → t1'.length = c.tstr →
      (array64 asP aSl ⋆ array64 osP oSl ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ R) m' → Q (0#64, ()) m')
    (hStep : ∀ (oSl' t0' t1' : List (BitVec 64)) (mJ : Mem 64),
      oSl'.length = c.ss → t0'.length = c.tstr → t1'.length = c.tstr →
      sbnSlotWf oSl' 0 c.maxLimbs →
      decodeSbnAt aSl 0 = Int.ofNat dVal * decodeSbnAt oSl' 0 →
      (array64 asP aSl ⋆ array64 osP oSl' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ R) mJ → Jv (v + 1#64, ()) mJ) :
    wp Γ Q X
      (eIdx asP 1#64 fun anA => Expr.load i64 (.var anA) fun an =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        Expr.let_ (opAdd (.var v) (.imm 1)) fun pv1 => Expr.jump Jv (.var pv1.fst, ()))
        Blocks.nil) fun Jif =>
        Expr.let_ (opCmp .eq (.var an) (.imm 0)) fun pAn0 => Expr.jnz (.var pAn0.fst)
          (eStoreAt osP (.imm 0) (.imm 0) <| eStoreAt osP (.imm 1) (.imm 0) <|
            Expr.jump Jif.fst ())
          (eIdx asP 2#64 fun a2 => eIdx dSlot 2#64 fun d2 =>
          Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
            (.var a2, .var an, .var d2, .var dnBv, .var tmp0, .var tmp1, ()) fun _ =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
            (.var tmp1, .var dnBv, ()) fun rRem => eJnzNe0 rRem.fst <|
          Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
            (.var tmp0, .var an, ()) fun qn => eIdx osP 0#64 fun o0 =>
          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pNg =>
            Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
            eStoreAt osP (.imm 1) (.var qn.fst) <| eIdx osP 2#64 fun o2 =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
              (.var o2, .var tmp0, .var qn.fst, ()) fun _ => Expr.jump Jif.fst ()) Blocks.nil)
            fun Jng => Expr.let_ (opCmp .eq (.var qn.fst) (.imm 0)) fun pQn0 =>
            Expr.jnz (.var pQn0.fst) (Expr.jump Jng.fst (.imm 0, ()))
              (eIdx asP 0#64 fun a0 => Expr.load i64 (.var a0) fun aNeg =>
               Expr.jump Jng.fst (.var aNeg, ())))) mV := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hmlTstr; have := c.hssLe
  have ⟨ha0, ha0', ha1⟩ := slot_idx01 aSl (by omega)
  sym =>
    fsteps_nogrp
    · ftactic => {
  refine wp_join_unit _ _ (fun mJ => ∃ oSl' t0' t1' : List (BitVec 64),
    oSl'.length = c.ss ∧ t0'.length = c.tstr ∧ t1'.length = c.tstr ∧ sbnSlotWf oSl' 0 c.maxLimbs ∧
    decodeSbnAt aSl 0 = Int.ofNat dVal * decodeSbnAt oSl' 0 ∧
    (array64 asP aSl ⋆ array64 osP oSl' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
      array64 dSlot dXs ⋆ R) mJ) ?_ ?_
  · rintro mJ ⟨oSl', t0', t1', ho'L, ht0', ht1', ho'Wf, hdec', hmJ⟩
    sym => fsteps; ftactic => exact hStep oSl' t0' t1' mJ ho'L ht0' ht1' ho'Wf hdec' hmJ
  · intro Jif hJif
    sym =>
      fsteps
      · ftactic => {
  rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
  have han0 : (aSl.getD 1 0#64).toNat = 0 := by rw [ha1] at hc; rw [hc]; rfl
  have ho2Eq : o2 = (oSl.set 0 0#64).set 1 0#64 := by rw [o2Eq, o1Eq]
  have ⟨hoWf, hoDec⟩ := sbnSlotWf_zero_write oSl c.maxLimbs (by wnf_omega)
  rw [← ho2Eq] at hoWf hoDec
  exact hJif m2 ⟨o2, t0V, t1V, by wnf_omega, ht0VL, ht1VL, hoWf,
    by rw [sbnSlot_zero_dec aSl c.maxLimbs haSlWf han0, hoDec, Int.mul_zero],
    by clear hm1 hmSl; exact div_sep_vs_0 hm2⟩ }
      · ftactic => {
  have hanPos : 0 < (aSl.getD 1 0#64).toNat := by rw [ha1] at hc; exact bv64_toNat_pos_of_ne hc
  have ⟨hneg01, hanLe, _, _, _, haDec⟩ := decodeSbnAt_eq_of_wf aSl c.maxLimbs haSlWf
  have haNeg01 : aSl.getD 0 0#64 = 0#64 ∨ aSl.getD 0 0#64 = 1#64 :=
    hneg01.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  let anBv := aSl.getD 1 0#64; let aMag := limbsVal ((aSl.drop 2).take anBv.toNat)
  rw [ha1]
  refine bn_divmod_slots_wp hDivMod hanPos hdnPos (by wnf_omega) (by wnf_omega)
    (by wnf_omega) (by wnf_omega)
    hdMsb (div_sep_vs_div hmSl)
    fun t0' t1' m1 ht0' ht1' hqV hrV hm1 => ?_
  rw [hdVal] at hqV hrV; clear hmSl
  apply bn_trim_wp hTrim (xs := t1') (R := array64 asP aSl ⋆ array64 dSlot dXs ⋆ array64 tmp0 t0' ⋆
      array64 osP oSl ⋆ R) (by wnf_omega) (div_sep_vs_t1 hm1)
  sym =>
    fsteps
    · ftactic => exact hFail t0' t1' m1 (by wnf_omega) (by wnf_omega) (div_sep_vs_fail hm1)
    · ftactic => {
  have hrem0 := mod_eq0_of_trim0 t1' dnBv.toNat aMag dVal (by wnf_omega) (by wnf_omega) hrV hc
  apply bn_trim_wp hTrim (xs := t0') (R := array64 asP aSl ⋆ array64 dSlot dXs ⋆ array64 tmp1 t1' ⋆
      array64 osP oSl ⋆ R) (by wnf_omega) (div_sep_vs_t0 hm1)
  let qnN := trimLenLoop t0' anBv.toNat
  have hanBvLe : anBv.toNat ≤ c.maxLimbs := hanLe
  have ⟨hqnLe, hqnBv, hqnTrim, hqTake⟩ := bn_trim_div_props t0' anBv.toNat aMag dVal
    (by wnf_omega) (by wnf_omega) hqV
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_tup _ _ (fun ⟨ng, ()⟩ m2 => m2 = m1 ∧
    ng = if qnN = 0 then 0#64 else aSl.getD 0 0#64) ?_ ?_
  · rintro ⟨ng, ⟨⟩⟩ m2 ⟨rfl, hng⟩
    sym => fsteps; ftactic =>
    rename_i m2 o1 o1Eq ho1 hm2 m3 o2 o2Eq ho2 hm3
    have ho2Eq : o2 = ng :: BitVec.ofNat 64 qnN :: oSl.drop 2 := by
      rw [o2Eq, o1Eq]; exact list_set01_eq oSl ng _ (by wnf_omega)
    rw [ho2Eq] at hm3; clear hm2 hm1
    refine bn_copy_into_slot_wp (body := oSl.drop 2) hCopy
      (by rw [List.length_drop, hqnBv]; wnf_omega)
      (by rw [hqnBv]; wnf_omega) (div_sep_vs_cp hm3) fun m4 hm4 => ?_
    rw [hqnBv] at hm4
    have hng01 : ng = 0#64 ∨ ng = 1#64 := by
      by_cases h0 : qnN = 0
      · exact Or.inl (by rw [hng]; simp only [h0, ↓reduceIte])
      · rw [hng]; simp only [h0, ↓reduceIte]; exact haNeg01
    have ⟨ho'Wf, ho'Dec⟩ := sbnSlotWf_of_trimmed_copy ng t0' (oSl.drop 2) c.maxLimbs qnN c.hml64
      (by wnf_omega) (by wnf_omega) (by rw [List.length_drop]; wnf_omega) hng01
      (fun hz => by rw [hng]; simp only [hz, ↓reduceIte])
      (by rw [hqTake]; exact hqnTrim)
    rw [hqTake, hng] at ho'Dec
    have haDec' : decodeSbnAt aSl 0 = if aSl.getD 0 0#64 = 0#64 then Int.ofNat aMag
        else -Int.ofNat aMag := by
      rw [haDec]; rcases haNeg01 with h0 | h1
      · simp only [h0, ↓reduceIte]; rfl
      · have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
        simp only [h1, h10, ↓reduceIte]; rfl
    refine hJif m4 ⟨_, t0', t1',
      by simp only [List.length_cons, List.length_append,
        List.length_take_of_le (show qnN ≤ t0'.length by wnf_omega), List.length_drop]; wnf_omega,
      by wnf_omega, by wnf_omega, ho'Wf,
      by rw [haDec', hng, ho'Dec]
         exact sbn_exact_div_trimmed (aSl.getD 0 0#64) aMag dVal qnN haNeg01 hqnTrim hrem0,
      div_sep_vs_done hm4⟩
  · intro Jng hJng
    sym =>
      fsteps
      · ftactic =>
          have hq0 := trimLenLoop_eq0_of_bv t0' anBv.toNat (by wnf_omega) hc
          exact hJng (0#64, ()) m1 ⟨rfl, by dsimp only [qnN]; simp only [hq0, ↓reduceIte]⟩
      · ftactic =>
          have hne : qnN ≠ 0 := fun h0 => hc (by dsimp only [qnN] at h0; rw [h0]; rfl)
          rw [ha0']; exact hJng (aSl.getD 0 0#64, ()) m1 ⟨rfl, by simp only [hne, ↓reduceIte]⟩ } } }

private theorem lia_ceildiv_bn_v_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {facts tmp0 tmp1 dSlot nVarsBv ssBv sbaseBv dbaseBv dnBv : BitVec 64}
    {fs0 t0 t1 dXs : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {srcId dVal : Nat} {exitExpr : Expr Val Cont [i64]}
    (hnvBv : nVarsBv.toNat = c.nVars) (hssBv : ssBv.toNat = c.ss)
    (hsbBv : sbaseBv.toNat = srcId * c.fstr) (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hfsL : fs0.length = c.maxFacts * c.fstr) (ht0L : t0.length = c.tstr)
    (ht1L : t1.length = c.tstr) (hdL : dXs.length = c.tstr)
    (hdnBv : dnBv = dXs.getD 1 0#64) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (hsrcWf : bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr srcId)
    (hm0 : (array64 facts fs0 ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆ R) m0)
    (hFail : ∀ (fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr →
      (array64 facts fs' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ R) m' →
      Q (0#64, ()) m')
    (hDone : ∀ (fsV t0V t1V : List (BitVec 64)) (mV : Mem 64),
      fsV.length = fs0.length → t0V.length = c.tstr → t1V.length = c.tstr →
      (array64 facts fsV ⋆ array64 tmp0 t0V ⋆ array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ R) mV →
      (∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64) →
      (∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
        decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
          Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
        Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
          (eSlotV facts sbaseBv ssBv pv.fst fun asPtr =>
          eSlotV facts dbaseBv ssBv pv.fst fun osPtr =>
          eIdx asPtr 1#64 fun anA => Expr.load i64 (.var anA) fun an =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 => Expr.jump Jv.fst (.var pv1.fst, ()))
            Blocks.nil) fun Jif =>
            Expr.let_ (opCmp .eq (.var an) (.imm 0)) fun pAn0 => Expr.jnz (.var pAn0.fst)
              (eStoreAt osPtr (.imm 0) (.imm 0) <| eStoreAt osPtr (.imm 1) (.imm 0) <|
                Expr.jump Jif.fst ())
              (eIdx asPtr 2#64 fun a2 => eIdx dSlot 2#64 fun d2 =>
              Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                (.var a2, .var an, .var d2, .var dnBv, .var tmp0, .var tmp1, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp1, .var dnBv, ()) fun rRem => eJnzNe0 rRem.fst <|
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp0, .var an, ()) fun qn => eIdx osPtr 0#64 fun o0 =>
              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pNg =>
                Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
                eStoreAt osPtr (.imm 1) (.var qn.fst) <| eIdx osPtr 2#64 fun o2 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (.var o2, .var tmp0, .var qn.fst, ()) fun _ => Expr.jump Jif.fst ()) Blocks.nil)
                fun Jng => Expr.let_ (opCmp .eq (.var qn.fst) (.imm 0)) fun pQn0 =>
                Expr.jnz (.var pQn0.fst) (Expr.jump Jng.fst (.imm 0, ()))
                  (eIdx asPtr 0#64 fun a0 => Expr.load i64 (.var a0) fun aNeg =>
                   Expr.jump Jng.fst (.var aNeg, ()))))
          exitExpr) Blocks.nil) fun Jv => Expr.jump Jv.fst (.imm 0, ())) m0 := by
  have := c.hml1; have := c.hml64; have := c.hnv; have := c.hss; have := c.hfstr
  have := c.hmlTstr; have := c.hssLe; have := c.hmfFstr
  have hsBnd := mul_step_le (k := c.fstr) hsrcLt
  have hdBnd : c.nFacts * c.fstr + c.fstr ≤ fs0.length := by
    have := mul_step_le (k := c.fstr) hnfLt; omega
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
    ∃ fsV t0V t1V : List (BitVec 64), v.toNat ≤ c.nVars ∧ fsV.length = fs0.length ∧
      t0V.length = c.tstr ∧ t1V.length = c.tstr ∧
      (array64 facts fsV ⋆ array64 tmp0 t0V ⋆ array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ R) mV ∧
      (∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64) ∧
      (∀ u, u < v.toNat → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
        decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
          Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
  refine wp_loop_tup _ _ Inv (fun ⟨v, ()⟩ => c.nVars - v.toNat) ?_ ?_
  · rintro ⟨v, ⟨⟩⟩ mV ⟨fsV, t0V, t1V, hvLe, hfsVL, ht0VL, ht1VL, hmV, hLtV, hDoneV⟩; intro Jv hJv
    refine wp_ult_jnz (fun hvLt' => ?_) (fun hvGe =>
      hDone fsV t0V t1V mV hfsVL ht0VL ht1VL hmV hLtV (fun u hu =>
        hDoneV u (by dsimp only at hvGe; omega)))
    have hvLt : v.toNat < c.nVars := by dsimp only at hvLt'; rwa [hnvBv] at hvLt'
    let aOff := srcId * c.fstr + 1 + (2 + v.toNat) * c.ss
    let oOff := c.nFacts * c.fstr + 1 + (2 + v.toNat) * c.ss
    have h2vLe := mul_step_le (k := c.ss) (show 2 + v.toNat < c.nVars + 2 by omega)
    let asPtr := facts + sbaseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
    let osPtr := facts + dbaseBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
    let aSl := (fsV.drop aOff).take c.ss; let oSl := (fsV.drop oOff).take c.ss
    have ⟨haSlL, haSlWf, haSlDec⟩ := bn_slot_of_lt_dst fs0 fsV aOff c.maxLimbs c.ss
      (c.nFacts * c.fstr) c.hss (by omega) (by omega) hLtV (hsrcWf (2 + v.toNat) (by omega))
    have hoSlL : oSl.length = c.ss := by simp only [oSl, List.length_take, List.length_drop]; omega
    obtain ⟨Gf, hOut, hIn⟩ := bn_slice2_ex facts asPtr osPtr fsV aOff oOff c.ss (by omega)
      (by omega) (addr_slot_v facts sbaseBv ssBv v _ c.ss hsbBv hssBv (by omega) c.hssLe (by omega))
      (addr_slot_v facts dbaseBv ssBv v _ c.ss hdbBv hssBv (by omega) c.hssLe (by omega))
    have hmSl : (array64 asPtr aSl ⋆ array64 osPtr oSl ⋆ array64 tmp0 t0V ⋆
        array64 tmp1 t1V ⋆ array64 dSlot dXs ⋆ Gf ⋆ R) mV := by
      rw [hOut] at hmV; exact div_sep_vl_in hmV
    clear hmV
    apply wp_eSlotV; apply wp_eSlotV
    refine lia_ceildiv_bn_v_step hTrim hCopy hDivMod c
      (asP := asPtr) (osP := osPtr) (R := Gf ⋆ R) (v := v) (Jv := Jv.fst)
      haSlL hoSlL ht0VL ht1VL hdL hdnBv hdnPos hdnLe hdMsb hdVal haSlWf (sep_assoc_r3 hmSl)
      (fun t0' t1' m' ht0' ht1' hm' => hFail fsV t0' t1' m' hfsVL ht0' ht1'
        (by rw [hOut]; exact div_sep_vl_fail hm'))
      (fun oSl' t0' t1' mJ ho'L ht0' ht1' ho'Wf hdec' hmJ => ?_)
    let fs' := fsV.take oOff ++ oSl' ++ fsV.drop (oOff + c.ss)
    have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
    refine hJv (v + 1#64, ()) mJ ⟨fs', t0', t1', by omega,
      by rw [list_splice_length fsV oSl' oOff c.ss (by omega) ho'L, hfsVL], ht0', ht1',
      by dsimp only [fs']; rw [← hIn oSl' ho'L]; exact div_sep_vl_done hmJ, fun k hk => by
        rw [list_splice_getD_lt fsV oSl' oOff c.ss k (by omega) (by omega)]; exact hLtV k hk,
      fun u hu => ?_⟩ (by dsimp only; omega)
    by_cases heq : u = v.toNat
    · subst heq
      exact ⟨sbnSlotWf_splice_self fsV oSl' oOff c.maxLimbs c.ss c.hss (by omega) ho'L ho'Wf,
        by rw [decodeSbnAt_splice_self fsV oSl' oOff c.maxLimbs c.ss c.hss (by omega) ho'L ho'Wf,
          ← haSlDec]; exact hdec'⟩
    · have ⟨hwu, hdu⟩ := hDoneV u (by omega)
      have hdisj : c.nFacts * c.fstr + 1 + (2 + u) * c.ss + c.ss ≤ oOff := by
        have := mul_step_le (k := c.ss) (show 2 + u < 2 + v.toNat by omega); omega
      exact ⟨sbnSlotWf_splice_disjoint fsV oSl' oOff c.ss _ c.maxLimbs (by omega) ho'L
          (Or.inl (by omega)) hwu,
        by rw [decodeSbnAt_splice_disjoint fsV oSl' oOff c.ss _ c.maxLimbs (by omega) ho'L
          (Or.inl (by omega)) hwu]; exact hdu⟩
  · intro Jv hJv; sym => fsteps; ftactic =>
    exact hJv (0#64, ()) m0 ⟨fs0, t0, t1, Nat.zero_le _, rfl, ht0L, ht1L, hm0,
      fun _ _ => rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩

private theorem lia_ceildiv_bn_kind2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {facts tmp tmp1 dSlot tsBv ocPtr sbaseBv dbaseBv dnBv cneg cq cr : BitVec 64}
    {fs0 fsV t0 t1 dXs t3 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {srcId cMag dVal : Nat} {exitExpr : Expr Val Cont [i64]}
    (hsbBv : sbaseBv.toNat = srcId * c.fstr) (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hocPtr : ocPtr = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)))
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hfs0L : fs0.length = c.maxFacts * c.fstr) (hfsVL : fsV.length = fs0.length)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr) (hdL : dXs.length = c.tstr)
    (ht3L : t3.length = c.tstr) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (hcqLe : cq.toNat ≤ c.maxLimbs) (hcneg01 : cneg = 0#64 ∨ cneg = 1#64)
    (ht0Val : limbsVal (t0.take cq.toNat) = cMag / dVal)
    (hqTrim : limbLenNat (cMag / dVal) = cq.toNat) (hcrIff : cr = 0#64 ↔ cMag % dVal = 0)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hsrcWf : bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr srcId)
    (hV1 : ∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
    (hm0 : (array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 tmp1 t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R) m0)
    (hFail : ∀ (fs' t0' t1' t3' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr → t3'.length = c.tstr →
      (array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3' ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ (fsE t0E t1E t3E : List (BitVec 64)) (mE : Mem 64),
      fsE.length = fs0.length → t0E.length = c.tstr → t1E.length = c.tstr → t3E.length = c.tstr →
      (array64 facts fsE ⋆ array64 tmp t0E ⋆ array64 tmp1 t1E ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3E ⋆ R) mE →
      (∀ k, k < c.nFacts * c.fstr → fsE.getD k 0#64 = fs0.getD k 0#64) →
      fsE.getD (c.nFacts * c.fstr) 0#64 = 2#64 →
      bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr c.nFacts →
      0 < decodeSbnAt fsE (c.nFacts * c.fstr + 1) →
      decodeSbnAt fs0 (srcId * c.fstr + 1) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1) →
      (if cneg = 0#64 then Int.ofNat cMag else -Int.ofNat cMag) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + c.ss) →
      (∀ u, u < c.nVars → decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsE (c.nFacts * c.fstr + 1 + (2 + u) * c.ss)) →
      wp Γ Q X exitExpr mE) :
    wp Γ Q X
      (eJnzNe0 cr <| eSlotD facts sbaseBv fun sdiv =>
       eIdx sdiv 1#64 fun sdnA => Expr.load i64 (.var sdnA) fun sdn =>
       eIdx sdiv 0#64 fun sd0A => Expr.load i64 (.var sd0A) fun sd0 =>
       Expr.let_ (opCmp .ne (.var sd0) (.imm 0)) fun pSd0 => Expr.jnz (.var pSd0.fst) eDivRet0
       (eJnz0 sdn <| eIdx sdiv 2#64 fun sd2 => eIdx dSlot 2#64 fun d2 =>
        eTmp3 tmp tsBv fun tmp3 =>
        Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
          (.var sd2, .var sdn, .var d2, .var dnBv, .var tmp1, .var tmp3, ()) fun _ =>
        eTmp3 tmp tsBv fun tmp3' =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (.var tmp3', .var dnBv, ()) fun rRem =>
        eJnzNe0 rRem.fst <|
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (.var tmp1, .var sdn, ()) fun ndn =>
        eJnz0 ndn.fst <| eStoreAt facts (.var dbaseBv) (.imm 2) <|
        eSlotD facts dbaseBv fun odiv => eStoreAt odiv (.imm 0) (.imm 0) <|
        eStoreAt odiv (.imm 1) (.var ndn.fst) <|
        eIdx odiv 2#64 fun od2 => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (.var od2, .var tmp1, .var ndn.fst, ()) fun _ =>
        eIdx ocPtr 0#64 fun o0 => eWriteOcCq ocPtr tmp cq cneg o0 exitExpr)) m0 := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hmlTstr; have := c.h2ssLe
  have := c.hmfFstr; let tmp3P := tmp + (3#64 * tsBv) * 8#64
  have hsBnd := mul_step_le (k := c.fstr) hsrcLt
  have hdBnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length := by
    have := mul_step_le (k := c.fstr) hnfLt; omega
  let sdOff := srcId * c.fstr + 1; let sdivPtr := facts + sbaseBv * 8#64 + 1#64 * 8#64
  let sdSl := (fsV.drop sdOff).take c.ss
  have ⟨hsdL, hsdWf, hsdDec⟩ := bn_slot_of_lt_dst fs0 fsV sdOff c.maxLimbs c.ss
    (c.nFacts * c.fstr) c.hss (by omega) (by omega) hLtV
    (by rw [show sdOff = srcId * c.fstr + 1 + 0 * c.ss by rw [Nat.zero_mul, Nat.add_zero]]
        exact hsrcWf 0 (by omega))
  obtain ⟨Gsd, hSdOut, _⟩ := bn_slice1_ex facts sdivPtr fsV sdOff c.ss (by omega)
    (addr_slot_d facts sbaseBv _ hsbBv (by omega))
  have hmSd : (array64 sdivPtr sdSl ⋆ array64 tmp t0 ⋆ array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3 ⋆ Gsd ⋆ R) m0 := by rw [hSdOut] at hm0; exact div_sep_k2_sd hm0
  have fail0 : Q (0#64, ()) m0 := hFail fsV t0 t1 t3 m0 hfsVL ht0L ht1L ht3L hm0
  have ⟨hsd0, hsd0', hsd1⟩ := slot_idx01 sdSl (by rw [hsdL]; omega); clear hm0
  dsimp only [sdivPtr] at hmSd hSdOut
  refine wp_ne_imm_jnz (fun _ => fail0) (fun hcrZ => ?_)
  have hcr0 : cMag % dVal = 0 := hcrIff.mp hcrZ
  apply wp_eSlotD
  generalize facts + sbaseBv * 8#64 + 1#64 * 8#64 = sdP at hmSd hSdOut ⊢
  sym =>
    fsteps
    · ftactic => exact fail0
    · ftactic => exact fail0
    · ftactic => {
  rename_i hsd0Z
  have hsdNeg0 : sdSl.getD 0 0#64 = 0#64 := by rwa [hsd0'] at hsd0Z
  have hsdnPos : 0 < (sdSl.getD 1 0#64).toNat := by rw [hsd1] at hc; exact bv64_toNat_pos_of_ne hc
  have ⟨_, hsdnLe, _, _, _, hsdDec0⟩ := decodeSbnAt_eq_of_wf sdSl c.maxLimbs hsdWf
  let sdnBv := sdSl.getD 1 0#64; let sdMag := limbsVal ((sdSl.drop 2).take sdnBv.toNat)
  have hsdVal : decodeSbnAt fs0 sdOff = Int.ofNat sdMag := by
    rw [← hsdDec, hsdDec0]
    have h0n : (sdSl.getD 0 0#64).toNat = 0 := by rw [hsdNeg0]; rfl
    simp only [h0n, ↓reduceIte]; rfl
  rw [hsd1]; refine bn_divmod_slots_wp hDivMod hsdnPos hdnPos (by wnf_omega)
    (by wnf_omega) (by wnf_omega)
    (by wnf_omega) hdMsb (div_sep_k2_div hmSd) fun t1' t3' m1 ht1' ht3' hqV hrV hm1 => ?_
  rw [hdVal] at hqV hrV
  have hRest1 : (array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ R) m1 := by rw [hSdOut]; exact div_sep_k2_sdback hm1
  clear hmSd hm1; sym => fsteps; ftactic =>
  apply bn_trim_wp hTrim (xs := t3') (R := array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆
      array64 dSlot dXs ⋆ R) (by wnf_omega) (div_sep_k2_tr3 hRest1)
  sym =>
    fsteps
    · ftactic => exact hFail fsV t0 t1' t3' m1 hfsVL ht0L (by wnf_omega) (by wnf_omega) hRest1
    · ftactic => {
  have hsdRem0 := mod_eq0_of_trim0 t3' dnBv.toNat sdMag dVal (by wnf_omega) (by wnf_omega) hrV hc
  apply bn_trim_wp hTrim (xs := t1') (R := array64 facts fsV ⋆ array64 tmp t0 ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ R) (by wnf_omega) (div_sep_k2_tr1 hRest1)
  let ndnN := trimLenLoop t1' sdnBv.toNat
  have hsdnBvLe : sdnBv.toNat ≤ c.maxLimbs := hsdnLe
  have ⟨hndnLe, hndnBv, hndnTrim, hndnTake⟩ := bn_trim_div_props t1' sdnBv.toNat sdMag dVal
    (by wnf_omega) (by wnf_omega) hqV
  let pDst := facts + dbaseBv * 8#64; let hdrSl := (fsV.drop (c.nFacts * c.fstr)).take (1 + c.ss)
  have hhdrL : hdrSl.length = 1 + c.ss := by
    simp only [hdrSl, List.length_take, List.length_drop]; wnf_omega
  obtain ⟨Ghdr, hHdrOut, hHdrIn⟩ := bn_slice1_ex facts pDst fsV (c.nFacts * c.fstr) (1 + c.ss)
    (by wnf_omega) (addr_mul8 facts dbaseBv (c.nFacts * c.fstr) hdbBv)
  have hmHdr : (array64 pDst hdrSl ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ Ghdr ⋆ R) m1 := by rw [hHdrOut] at hRest1; exact div_sep_k2_hdr hRest1
  clear hRest1; sym =>
    fsteps
    · ftactic =>
        exact hFail fsV t0 t1' t3' m1 hfsVL ht0L (by wnf_omega) (by wnf_omega)
          (by rw [hHdrOut]; exact div_sep_k2_hdrf hmHdr)
    · ftactic => {
  rename_i m2 pk1 pk1Eq hpk1 hm2 m3 pk2 pk2Eq hpk2 hm3 m4 pk3 pk3Eq hpk3 hm4
  have hndnPos : 0 < ndnN := Nat.pos_of_ne_zero fun h0 => hc (by
    dsimp only [ndnN, sdnBv] at h0; rw [h0]; rfl)
  have hqPos : 0 < sdMag / dVal := limbLenNat_pos_iff.mp (by wnf_omega)
  have hpk3Eq : pk3 = 2#64 :: 0#64 :: BitVec.ofNat 64 ndnN :: hdrSl.drop 3 := by
    rw [pk3Eq, pk2Eq, pk1Eq]; exact list_set012_eq hdrSl _ _ _ (by wnf_omega)
  have hsplit3 : ∀ bs : List (BitVec 64), array64 pDst (2#64 :: 0#64 :: BitVec.ofNat 64 ndnN :: bs)
      = (array64 pDst [2#64, 0#64, BitVec.ofNat 64 ndnN] ⋆ array64 (pDst + 24#64) bs) := fun bs =>
    by simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] using
        array64_append pDst [2#64, 0#64, BitVec.ofNat 64 ndnN] bs
  have h24 : facts + dbaseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
      2#64 * (8 : BitVec 64) = pDst + 24#64 := by
    dsimp only [pDst]; rw [BitVec.add_assoc]; rfl
  apply wp_call_of_spec; apply hCopy
  dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨hdrSl.drop 3, t1', array64 pDst [2#64, 0#64, BitVec.ofNat 64 ndnN] ⋆ array64 tmp t0 ⋆
      array64 dSlot dXs ⋆ array64 tmp3P t3' ⋆ Ghdr ⋆ R, by rw [List.length_drop, hndnBv]; wnf_omega,
    by rw [hndnBv]; wnf_omega,
    by rw [hpk3Eq, hsplit3] at hm4; rw [h24]; clear hmHdr hm2 hm3; exact div_sep_k2_cp hm4,
    fun m5 hm5 => ?_⟩
  clear hmHdr hm2 hm3 hm4; rw [hndnBv, h24] at hm5
  let body' := t1'.take ndnN ++ (hdrSl.drop 3).drop ndnN
  let odiv' := 0#64 :: BitVec.ofNat 64 ndnN :: body'
  have hodivL : odiv'.length = c.ss := by
    simp only [odiv', body', List.length_cons, List.length_append,
      List.length_take_of_le (show ndnN ≤ t1'.length by wnf_omega), List.length_drop]; wnf_omega
  let fs1 := fsV.take (c.nFacts * c.fstr) ++ (2#64 :: odiv') ++
    fsV.drop (c.nFacts * c.fstr + (1 + c.ss))
  have ⟨hodivWf, hodivDec⟩ := sbnSlotWf_of_trimmed_copy 0#64 t1' (hdrSl.drop 3) c.maxLimbs ndnN
    c.hml64 (by wnf_omega) (by wnf_omega) (by simp only [List.length_drop]; wnf_omega)
    (Or.inl rfl) (fun _ => rfl) (by rw [hndnTake]; exact hndnTrim)
  rw [hndnTake] at hodivDec; simp only [↓reduceIte] at hodivDec
  have ⟨hfs1L0, hfs1K, hfs1DivWf, hfs1DivDec⟩ := bn_splice_cons_div fsV odiv' 2#64
    (c.nFacts * c.fstr) c.maxLimbs c.ss c.hss (by wnf_omega) hodivL hodivWf
  have hfs1L : fs1.length = fsV.length := hfs1L0
  rw [hodivDec] at hfs1DivDec
  have hfs1Lt : ∀ k, k < c.nFacts * c.fstr → fs1.getD k 0#64 = fs0.getD k 0#64 := fun k hk => by
    rw [list_splice_getD_lt fsV (2#64 :: odiv') _ (1 + c.ss) k (by wnf_omega) hk]; exact hLtV k hk
  have hfs1V : ∀ u, u < c.nVars → sbnSlotWf fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs
      ∧ decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fs1 (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) := fun u hu => by
    have ⟨hwu, hdu⟩ := hV1 u hu; have := Nat.mul_le_mul_right c.ss (show 1 ≤ 2 + u by wnf_omega)
    exact ⟨sbnSlotWf_splice_disjoint fsV (2#64 :: odiv') _ (1 + c.ss) _ c.maxLimbs (by wnf_omega)
        (by simp only [List.length_cons, hodivL]; wnf_omega) (Or.inr (by wnf_omega)) hwu,
      by rw [decodeSbnAt_splice_disjoint fsV (2#64 :: odiv') _ (1 + c.ss) _ c.maxLimbs
           (by wnf_omega) (by simp only [List.length_cons, hodivL]; wnf_omega)
           (Or.inr (by wnf_omega)) hwu]
         exact hdu⟩
  let ocOff := c.nFacts * c.fstr + 1 + c.ss; let ocSl := (fs1.drop ocOff).take c.ss
  obtain ⟨Goc, hOcOut, hOcIn⟩ := bn_slice1_ex facts ocPtr fs1 ocOff c.ss (by wnf_omega) hocPtr
  have hmOc : (array64 ocPtr ocSl ⋆ array64 tmp t0 ⋆ (array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3' ⋆ Goc ⋆ R)) m5 := by
    have h : (array64 facts fs1 ⋆ array64 tmp t0 ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
        array64 tmp3P t3' ⋆ R) m5 := by
      dsimp only [fs1]; rw [← hHdrIn (2#64 :: odiv')
        (by simp only [List.length_cons, hodivL]; wnf_omega), hsplit3 body']
      exact div_sep_k2_oc hm5
    rw [hOcOut] at h; clear hm5; exact div_sep_k2_oc2 h
  clear hm5; sym => fsteps_nogrp; ftactic =>
  refine lia_ceildiv_bn_write_oc_cq hCopy rfl c.hml64 hcqLe
    (by simp only [ocSl, List.length_take, List.length_drop]; wnf_omega) (by wnf_omega)
    hcneg01 (by rw [ht0Val]; exact hqTrim) hmOc fun ocSl' m6 ho'L ho'Wf ho'Dec hm6 => ?_
  have ho'L' : ocSl'.length = c.ss := by
    simp only [ocSl, List.length_take, List.length_drop] at ho'L; wnf_omega
  let fsE := fs1.take ocOff ++ ocSl' ++ fs1.drop (ocOff + c.ss)
  have ⟨hEL, hELt, hEK, hEWf, hEDiv, hEOc, hEV⟩ := ceildiv_splice_gen c fs0 fs1 ocSl' 2#64 srcId
    dVal (by wnf_omega) (by wnf_omega) hfs1Lt hfs1K hfs1DivWf hfs1V ho'L' ho'Wf
  rw [hfs1DivDec] at hEDiv; rw [ho'Dec, ht0Val] at hEOc
  refine hDone fsE t0 t1' t3' m6 hEL ht0L (by wnf_omega) (by wnf_omega)
    (by dsimp only [fsE]; rw [← hOcIn ocSl' ho'L']; exact div_sep_k2_done hm6) hELt hEK hEWf
    (by rw [hEDiv]; exact Int.ofNat_lt.mpr hqPos) ?_ ?_ hEV
  · rw [hsdVal, hEDiv]
    have hdm : dVal * (sdMag / dVal) = sdMag := by have := Nat.div_add_mod sdMag dVal; wnf_omega
    change (sdMag : Int) = (dVal : Int) * ((sdMag / dVal : Nat) : Int); rw [← Int.natCast_mul, hdm]
  · rw [hEOc]; exact sbn_exact_div_trimmed cneg cMag dVal cq.toNat hcneg01 hqTrim hcr0 } } }

private theorem lia_ceildiv_bn_const_div {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (c : DivCfg)
    {facts tmp tmp1P dSlot ssBv sbaseBv dbaseBv dnBv : BitVec 64}
    {fs0 fsV t0V t1V dXs : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {srcId dVal : Nat}
    {exitExpr : Tup Val [i64] → BitVec 64 → Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hssBv : ssBv.toNat = c.ss) (hsbBv : sbaseBv.toNat = srcId * c.fstr)
    (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hfs0L : fs0.length = c.maxFacts * c.fstr) (hfsVL : fsV.length = fs0.length)
    (ht0VL : t0V.length = c.tstr) (ht1VL : t1V.length = c.tstr) (hdL : dXs.length = c.tstr)
    (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hsrcWf : bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr srcId)
    (hmV : (array64 facts fsV ⋆ array64 tmp t0V ⋆ array64 tmp1P t1V ⋆ array64 dSlot dXs ⋆ R) mV)
    (hDone : ∀ (ocP cnegBv cq cr : BitVec 64) (t0C t1C : List (BitVec 64)) (mC : Mem 64)
      (cMag : Nat),
      ocP = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)) →
      (cnegBv = 0#64 ∨ cnegBv = 1#64) →
      decodeSbnAt fs0 (srcId * c.fstr + 1 + c.ss) =
        (if cnegBv = 0#64 then Int.ofNat cMag else -Int.ofNat cMag) →
      t0C.length = c.tstr → t1C.length = c.tstr → cq.toNat ≤ c.maxLimbs →
      limbsVal (t0C.take cq.toNat) = cMag / dVal → limbLenNat (cMag / dVal) = cq.toNat →
      (cr = 0#64 ↔ cMag % dVal = 0) →
      (array64 facts fsV ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆ array64 dSlot dXs ⋆ R) mC →
      wp Γ Q X (exitExpr (ocP, ()) cnegBv (cq, cr, ())) mC) :
    wp Γ Q X
      (eSlotC facts sbaseBv ssBv fun cs =>
       eSlotD facts dbaseBv fun p4 =>
       Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
       Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun oc =>
       eIdx cs 0#64 fun c0A => Expr.load i64 (.var c0A) fun cneg =>
       eIdx cs 1#64 fun c1A => Expr.load i64 (.var c1A) fun cn =>
       Expr.group (sig := [[i64, i64]])
         (fun _ => Blocks.cons (fun pCqCr => exitExpr oc cneg pCqCr) Blocks.nil)
         fun Jcn =>
           Expr.let_ (opCmp .ugt (.var cn) (.imm 0)) fun pGt =>
           Expr.jnz (.var pGt.fst)
             (eIdx cs 2#64 fun c2 => eIdx dSlot 2#64 fun d2 =>
              Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                (.var c2, .var cn, .var d2, .var dnBv, .var tmp, .var tmp1P, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp, .var cn, ()) fun cq =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp1P, .var dnBv, ()) fun cr =>
              Expr.jump Jcn.fst (.var cq.fst, .var cr.fst, ()))
             (Expr.jump Jcn.fst (.imm 0, .imm 0, ()))) mV := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hmlTstr; have := c.h2ssLe
  have := c.hmfFstr
  have hsBnd := mul_step_le (k := c.fstr) hsrcLt
  have hdBnd : c.nFacts * c.fstr + c.fstr ≤ fsV.length := by
    have := mul_step_le (k := c.fstr) hnfLt; omega
  let csOff := srcId * c.fstr + 1 + c.ss
  let csPtr := facts + sbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  let ocPtr := facts + dbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  have hocPtr : ocPtr = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)) :=
    addr_slot_c facts dbaseBv ssBv _ c.ss hdbBv hssBv (by omega) c.hssLe
  let csSl := (fsV.drop csOff).take c.ss
  have ⟨hcsSlL, hcsSlWf, hcsSlDec⟩ := bn_slot_of_lt_dst fs0 fsV csOff c.maxLimbs c.ss
    (c.nFacts * c.fstr) c.hss (by omega) (by omega) hLtV
    (by rw [show csOff = srcId * c.fstr + 1 + 1 * c.ss by rw [Nat.one_mul]]
        exact hsrcWf 1 (by omega))
  have ⟨hcNeg01N, hcnLe, _, _, _, hcsDec0⟩ := decodeSbnAt_eq_of_wf csSl c.maxLimbs hcsSlWf
  have hcNeg01 : csSl.getD 0 0#64 = 0#64 ∨ csSl.getD 0 0#64 = 1#64 :=
    hcNeg01N.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  let cnegBv := csSl.getD 0 0#64; let cnBv := csSl.getD 1 0#64
  let cMag := limbsVal ((csSl.drop 2).take cnBv.toNat)
  have hcsDec' : decodeSbnAt fs0 csOff = if cnegBv =
    0#64 then Int.ofNat cMag else -Int.ofNat cMag := by
    rw [← hcsSlDec, hcsDec0]; rcases hcNeg01 with h0 | h1
    · simp only [h0, ↓reduceIte, cnegBv]; rfl
    · have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [h1, h10, ↓reduceIte, cnegBv]; rfl
  obtain ⟨Gcs, hCsOut, _⟩ := bn_slice1_ex facts csPtr fsV csOff c.ss (by omega)
    (addr_slot_c facts sbaseBv ssBv _ c.ss hsbBv hssBv (by omega) c.hssLe)
  have hmCs : (array64 csPtr csSl ⋆ array64 dSlot dXs ⋆ array64 tmp t0V ⋆ array64 tmp1P t1V ⋆
      (Gcs ⋆ R)) mV := by rw [hCsOut] at hmV; exact div_sep_cd_in hmV
  have ⟨_, hcs0', hcs1⟩ := slot_idx01 csSl (by rw [hcsSlL]; omega); clear hmV
  dsimp only [csPtr] at hmCs hCsOut; dsimp only [ocPtr] at hocPtr
  apply wp_eSlotC; apply wp_eSlotC_tup
  generalize facts + sbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64 = csP at hmCs hCsOut ⊢
  generalize facts + dbaseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64 = ocP at hocPtr ⊢
  sym => fsteps_nogrp; ftactic =>
  rw [hcs0', hcs1]
  refine wp_join_tup _ _ (fun ⟨cq, cr, ()⟩ mC => ∃ t0C t1C : List (BitVec 64), t0C.length = c.tstr ∧
    t1C.length = c.tstr ∧ cq.toNat ≤ c.maxLimbs ∧ limbsVal (t0C.take cq.toNat) = cMag / dVal ∧
    limbLenNat (cMag / dVal) = cq.toNat ∧ (cr = 0#64 ↔ cMag % dVal = 0) ∧ (array64 csP csSl ⋆
      array64 dSlot dXs ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆ Gcs ⋆ R) mC) ?_ ?_
  · rintro ⟨cq, cr, ⟨⟩⟩ mC ⟨t0C, t1C, ht0CL, ht1CL, hcqLe, ht0Val, hqTrim, hcrIff, hmC⟩
    have hmCRe : (array64 facts fsV ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆
        array64 dSlot dXs ⋆ R) mC := by rw [hCsOut]; exact div_sep_cd_back hmC
    clear hmC hmCs
    exact hDone ocP cnegBv cq cr t0C t1C mC cMag hocPtr hcNeg01 hcsDec' ht0CL ht1CL hcqLe ht0Val
      hqTrim hcrIff hmCRe
  · intro Jcn hJcn; sym =>
      fsteps
      · ftactic => {
  have hcnPos : 0 < cnBv.toNat := by dsimp only [cnBv]; wnf_omega
  have hcnBvLe : cnBv.toNat ≤ c.maxLimbs := hcnLe
  refine bn_divmod_slots_wp hDivMod hcnPos hdnPos (by wnf_omega) (by wnf_omega)
    (by wnf_omega) (by wnf_omega)
    hdMsb hmCs fun t0' t1' m1 ht0' ht1' hqV hrV hm1 => ?_
  rw [hdVal] at hqV hrV
  clear hmCs; apply bn_trim_wp hTrim (xs := t0') (R := array64 csP csSl ⋆ array64 dSlot dXs ⋆
      array64 tmp1P t1' ⋆ Gcs ⋆ R) (by wnf_omega) (div_sep_cd_tr0 hm1)
  apply bn_trim_wp hTrim (xs := t1') (R := array64 csP csSl ⋆ array64 dSlot dXs ⋆ array64 tmp t0' ⋆
      Gcs ⋆ R) (by wnf_omega) (div_sep_cd_tr1 hm1)
  have ⟨hcqLe, hcqBv, hqTrim, hqTake⟩ := bn_trim_div_props t0' cnBv.toNat cMag dVal
    (by wnf_omega) (by wnf_omega) hqV
  have hcrIff : BitVec.ofNat 64 (trimLenLoop t1' dnBv.toNat) = 0#64 ↔ cMag % dVal = 0 :=
    ⟨mod_eq0_of_trim0 t1' dnBv.toNat cMag dVal (by wnf_omega) (by wnf_omega) hrV, fun h0 => by
      have ht := limbLenNat_trimLenLoop (xs := t1') (n := dnBv.toNat) (by wnf_omega)
      rw [hrV, h0] at ht; rw [← ht]; rfl⟩
  have hcqBv' : (BitVec.ofNat 64 (trimLenLoop t0' (csSl.getD 1 0#64).toNat)).toNat =
      trimLenLoop t0' cnBv.toNat := hcqBv
  exact hJcn (_, _, ()) m1 ⟨t0', t1', by wnf_omega, by wnf_omega, by
    simp only [arg_val_var]; rw [hcqBv']; wnf_omega,
    by simp only [arg_val_var]; rw [hcqBv']; exact hqTake,
    by simp only [arg_val_var]; rw [hcqBv']; exact hqTrim, hcrIff, div_sep_cd_out hm1⟩ }
      · ftactic => {
  have h0n : (0 : BitVec 64).toNat = 0 := rfl
  have hcn0 : cnBv.toNat = 0 := by dsimp only [cnBv]; wnf_omega
  have hcMag0 : cMag = 0 := by dsimp only [cMag]; rw [hcn0]; rfl
  exact hJcn (0#64, 0#64, ()) mV ⟨t0V, t1V, ht0VL, ht1VL, Nat.zero_le _,
    by rw [hcMag0, Nat.zero_div]; rfl, by rw [hcMag0, Nat.zero_div]; rfl,
    by simp only [hcMag0, Nat.zero_mod], div_sep_cd_zero hmCs⟩ }

private theorem lia_ceildiv_bn_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (c : DivCfg)
    {mPtr facts tmp tmp1P dSlot tsBv ocP nfBv maxLimbsBv sbaseBv dbaseBv dnBv skind cnegBv cq cr :
      BitVec 64}
    {ms0 ms2 fs0 fsV t0C t1C dXs t3 : List (BitVec 64)} {R : Mem 64 → Prop} {mC : Mem 64}
    {srcId cMag dVal : Nat}
    (hnfBv : nfBv = ms0.getD 1 0#64) (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts)
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs)
    (hsbBv : sbaseBv.toNat = srcId * c.fstr) (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hocPtr : ocP = facts + BitVec.ofNat 64 (8 * (c.nFacts * c.fstr + 1 + c.ss)))
    (hskEq : skind = fs0.getD (srcId * c.fstr) 0#64) (hskLe : skind.toNat ≤ 2)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hms0L : ms0.length = 16) (hms2L : ms2.length = 16)
    (hms2Pres : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms0.getD k 0#64)
    (hfs0L : fs0.length = c.maxFacts * c.fstr) (hfsVL : fsV.length = fs0.length)
    (ht0CL : t0C.length = c.tstr) (ht1CL : t1C.length = c.tstr)
    (hdL : dXs.length = c.tstr) (ht3L : t3.length = c.tstr)
    (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal) (hdMagPos : 0 < dVal)
    (hcqLe : cq.toNat ≤ c.maxLimbs) (hcNeg01 : cnegBv = 0#64 ∨ cnegBv = 1#64)
    (ht0Val : limbsVal (t0C.take cq.toNat) = cMag / dVal)
    (hqTrim : limbLenNat (cMag / dVal) = cq.toNat) (hcrIff : cr = 0#64 ↔ cMag % dVal = 0)
    (hcsDec' : decodeSbnAt fs0 (srcId * c.fstr + 1 + c.ss) =
      if cnegBv = 0#64 then Int.ofNat cMag else -Int.ofNat cMag)
    (hLtV : ∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs0.getD k 0#64)
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr i)
    (hDoneV : ∀ u, u < c.nVars → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fs0 (srcId * c.fstr + 1 + (2 + u) * c.ss) =
        Int.ofNat dVal * decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss))
    (hmCRe : (array64 mPtr ms2 ⋆ array64 facts fsV ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R) mC)
    (hFail : ∀ (fs' t0' t1' t3' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms2 ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms3 fsE t0E t1E t3E : List (BitVec 64)) (mF : Mem 64),
      ms3.length = 16 → fsE.length = fs0.length →
      t0E.length = c.tstr → t1E.length = c.tstr → t3E.length = c.tstr →
      (array64 mPtr ms3 ⋆ array64 facts fsE ⋆ array64 tmp t0E ⋆ array64 tmp1P t1E ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3E ⋆ R) mF →
      BnMetaSameCfg ms0 ms3 → ms3.getD 3 0#64 = ms0.getD 3 0#64 →
      (ms3.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms3.getD 10 0#64 = ms2.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs0 c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (decodeBnFact fs0 c.nVars c.ss c.fstr srcId).holds ctx →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        eIdx mPtr 1#64 fun m1 => Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
        Expr.store (t := i64) (.var nf1.fst) (.var m1) (Expr.ret (.imm (t := i64) 1, ())))
        Blocks.nil) fun Jend =>
        Expr.let_ (opCmp .eq (.var skind) (.imm 0)) fun pSk0 => Expr.jnz (.var pSk0.fst)
          (eStoreAt facts (.var dbaseBv) (.imm 0) <|
           Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
             eStoreAt facts (.var d1.fst) (.imm 0) <|
           Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
             eStoreAt facts (.var d2.fst) (.imm 0) <|
           Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             Expr.jump Jend.fst ()) Blocks.nil)
             fun Jinner =>
             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               eIdx ocP 0#64 fun o0 => eWriteOcCq ocP tmp cq cnegBv o0 (Expr.jump Jinner.fst ()))
               Blocks.nil) fun Jscf =>
               Expr.let_ (opCmp .eq (.var cnegBv) (.imm 0)) fun pC0 =>
               Expr.jnz (.var pC0.fst)
                 (Expr.let_ (opCmp .ne (.var cr) (.imm 0)) fun pCr =>
                  Expr.jnz (.var pCr.fst)
                    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
                      (.var tmp, .var cq, .var tmp1P, ()) fun q1 =>
                     Expr.let_ (opCmp .ugt (.var q1.fst) (.var maxLimbsBv)) fun pOv =>
                     Expr.jnz (.var pOv.fst) eDivRet0
                       (eStoreAt ocP (.imm 0) (.imm 0) <| eStoreAt ocP (.imm 1) (.var q1.fst) <|
                        eIdx ocP 2#64 fun o2 => Expr.call (as := [i64, i64, i64]) (bs :=
                          []) "bn_copy"
                          (.var o2, .var tmp1P, .var q1.fst, ()) fun _ => Expr.jump Jinner.fst ()))
                    (Expr.jump Jscf.fst ()))
                 (Expr.jump Jscf.fst ()))
          (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.jump Jend.fst ()) Blocks.nil)
            fun Jend1 =>
            Expr.let_ (opCmp .eq (.var skind) (.imm 1)) fun pSk1 => Expr.jnz (.var pSk1.fst)
              (eJnzNe0 cr <| eStoreAt facts (.var dbaseBv) (.imm 1) <|
               Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
                 eStoreAt facts (.var d1.fst) (.imm 0) <|
               Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
                 eStoreAt facts (.var d2.fst) (.imm 0) <|
               eIdx ocP 0#64 fun o0 => eWriteOcCq ocP tmp cq cnegBv o0 (Expr.jump Jend1.fst ()))
              (eJnzNe0 cr <| eSlotD facts sbaseBv fun sdiv =>
               eIdx sdiv 1#64 fun sdnA => Expr.load i64 (.var sdnA) fun sdn =>
               eIdx sdiv 0#64 fun sd0A => Expr.load i64 (.var sd0A) fun sd0 =>
               Expr.let_ (opCmp .ne (.var sd0) (.imm 0)) fun pSd0 =>
                 Expr.jnz (.var pSd0.fst) eDivRet0
               (eJnz0 sdn <| eIdx sdiv 2#64 fun sd2 => eIdx dSlot 2#64 fun d2 =>
                eTmp3 tmp tsBv fun tmp3 =>
                Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                  (.var sd2, .var sdn, .var d2, .var dnBv, .var tmp1P, .var tmp3, ()) fun _ =>
                eTmp3 tmp tsBv fun tmp3' =>
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp3', .var dnBv, ()) fun rRem =>
                eJnzNe0 rRem.fst <|
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp1P, .var sdn, ()) fun ndn =>
                eJnz0 ndn.fst <| eStoreAt facts (.var dbaseBv) (.imm 2) <|
                eSlotD facts dbaseBv fun odiv => eStoreAt odiv (.imm 0) (.imm 0) <|
                eStoreAt odiv (.imm 1) (.var ndn.fst) <|
                eIdx odiv 2#64 fun od2 => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (.var od2, .var tmp1P, .var ndn.fst, ()) fun _ =>
                eIdx ocP 0#64 fun o0 => eWriteOcCq ocP tmp cq cnegBv o0 (Expr.jump Jend1.fst
                  ()))))) mC := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hmlTstr; have := c.h2ssLe
  have := c.hmf; have := c.hmfFstr; have := c.htstrLe; let tmp3P := tmp + (3#64 * tsBv) * 8#64
  have hdIntPos : (0 : Int) < Int.ofNat dVal := Int.ofNat_lt.mpr hdMagPos
  have hdbBnd : c.nFacts * c.fstr + c.fstr ≤ fs0.length := by
    have := mul_step_le (k := c.fstr) hnfLt; omega
  let ocOff := c.nFacts * c.fstr + 1 + c.ss
  let PostEnd : Mem 64 → Prop := fun mE => ∃ fsE t0E t1E t3E : List (BitVec 64),
    fsE.length = fs0.length ∧ t0E.length = c.tstr ∧ t1E.length = c.tstr ∧ t3E.length = c.tstr ∧
    (array64 mPtr ms2 ⋆ array64 facts fsE ⋆ array64 tmp t0E ⋆
      array64 tmp1P t1E ⋆ array64 dSlot dXs ⋆ array64 tmp3P t3E ⋆ R) mE ∧
    (∀ k, k < c.nFacts * c.fstr → fsE.getD k 0#64 = fs0.getD k 0#64) ∧
    bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr c.nFacts ∧
    ∀ ctx, (decodeBnFact fs0 c.nVars c.ss c.fstr srcId).holds ctx →
      (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx
  refine wp_join_unit _ _ PostEnd ?_ ?_
  · rintro mE ⟨fsE, t0E, t1E, t3E, hfsEL, ht0EL, ht1EL, ht3EL, hmE, hELt, hEWf, hESnd⟩
    sym => fsteps; ftactic =>
    rename_i mF ms3 ms3Eq hms3L hmF
    have ⟨hms3L', hSame, hSp, hNf, hOff3⟩ := bn_meta_finish_set1 ms0 ms2 hms0L hms2L
      (by wnf_omega) hms2Pres
    rw [hnfBv] at ms3Eq; rw [← ms3Eq] at hms3L' hSame hSp hNf hOff3
    have ⟨hPresDec, hPresWf⟩ := bnFact_pres_of_lt_dst c fs0 fsE hfsEL (by wnf_omega) hELt hfWfAll
    refine hOk ms3 fsE t0E t1E t3E mF hms3L' hfsEL ht0EL ht1EL ht3EL
      (by clear hmE; exact div_sep_dp_ok hmF)
      hSame hSp hNf hOff3 hPresDec (fun i hi => by
        by_cases hlt : i < c.nFacts; · exact hPresWf i hlt
        · rw [show i = c.nFacts by wnf_omega]; exact hEWf) hESnd
  · intro Jend hJend; refine wp_eq_imm_jnz (fun hsk0 => ?_) (fun hskNe0 => ?_)
    · sym => fsteps_nogrp; ftactic => {
  rename_i m3 fs1 fs1Eq hfs1L hm3 m4 fs2 fs2Eq hfs2L hm4 m5 fs3 fs3Eq hfs3L hm5
  have hfs3Eq : fs3 = ((fsV.set (c.nFacts * c.fstr) 0#64).set (c.nFacts * c.fstr + 1) 0#64).set
      (c.nFacts * c.fstr + 2) 0#64 := by rw [fs3Eq, fs2Eq, fs1Eq, hdbBv]
  have ⟨h3L, h3Lt, h3K, h3Div, h3V⟩ := ceildiv_set_hdr_v c fs0 fsV 0#64 srcId dVal hfsVL
    (by wnf_omega) hLtV hDoneV
  rw [← hfs3Eq] at h3L h3Lt h3K h3Div h3V
  obtain ⟨Goc, hOcOut, hOcIn⟩ := bn_slice1_ex facts ocP fs3 ocOff c.ss (by wnf_omega) hocPtr
  let ocSl := (fs3.drop ocOff).take c.ss
  have hmOc : (array64 ocP ocSl ⋆ array64 tmp t0C ⋆ array64 tmp1P t1C ⋆ (array64 mPtr ms2 ⋆
      array64 dSlot dXs ⋆ array64 tmp3P t3 ⋆ Goc ⋆ R)) m5 := by
    rw [hOcOut] at hm5; clear hm3 hm4 hmCRe; exact div_sep_dp_oc hm5
  clear hm3 hm4 hm5 hmCRe
  let P0 : Mem 64 → Prop := fun mE => ∃ ocSl' t1' : List (BitVec 64), ocSl'.length = c.ss ∧
    t1'.length = c.tstr ∧ sbnSlotWf ocSl' 0 c.maxLimbs ∧
    decodeSbnAt ocSl' 0 = ceilDivInt (if cnegBv = 0#64 then Int.ofNat cMag else -Int.ofNat cMag)
      (Int.ofNat dVal) ∧ (array64 ocP ocSl' ⋆ array64 tmp t0C ⋆ array64 tmp1P t1' ⋆
      array64 mPtr ms2 ⋆ array64 dSlot dXs ⋆ array64 tmp3P t3 ⋆ Goc ⋆ R) mE
  refine wp_join_unit _ _ P0 ?_ ?_
  · rintro m6 ⟨ocSl', t1', ho'L, ht1', ho'Wf, ho'Dec, hm6⟩
    let fsE := fs3.take ocOff ++ ocSl' ++ fs3.drop (ocOff + c.ss)
    have ⟨hEL, hELt, hEK, hEWf, _, hEOc, hEV⟩ := ceildiv_splice_gen c fs0 fs3 ocSl' 0#64 srcId dVal
      h3L (by wnf_omega) h3Lt h3K h3Div h3V ho'L ho'Wf
    refine hJend m6 ⟨fsE, t0C, t1', t3, hEL, ht0CL, ht1', ht3L,
      by dsimp only [fsE]; rw [← hOcIn ocSl' ho'L]; exact div_sep_dp_done hm6, hELt, hEWf,
      fun ctx hsrc => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr c.cap
        c.astr).ceildiv_rule_holds ctx fs0 fsE srcId c.nFacts (Int.ofNat dVal) hdIntPos hsrc
        (by rw [hskEq] at hsk0; unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
            rw [hEK, hsk0]; rfl)
        (fun v hv => by
          have hv' : v < c.nVars := hv
          unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv',
            Option.map_some, Option.getD_some]
          exact hEV v hv')
        (Or.inl ⟨by rw [hskEq] at hsk0; unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                    rw [hsk0]; rfl,
          by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hEOc, ho'Dec, hcsDec']⟩)⟩
  · intro Jinner hJinner
    refine wp_join_unit _ _ (fun mS => mS = m5 ∧ (cnegBv = 1#64 ∨ cMag % dVal = 0)) ?_ ?_
    · rintro mS ⟨rfl, hElse⟩; sym => fsteps_nogrp; ftactic =>
      refine lia_ceildiv_bn_write_oc_cq hCopy (ocSl := ocSl) (t0 := t0C) rfl c.hml64 hcqLe
        (by simp only [ocSl, List.length_take, List.length_drop]; wnf_omega) (by wnf_omega)
        hcNeg01 (by rw [ht0Val]; exact hqTrim) (div_sep_dp_cq hmOc)
        fun ocSl' m6 ho'L hw hd hm6 => ?_
      rw [ht0Val] at hd
      exact hJinner m6 ⟨ocSl', t1C,
        by simp only [ocSl, List.length_take, List.length_drop] at ho'L; wnf_omega,
        ht1CL, hw,
        (by rw [hd]
            exact sbn_ceil_div_int_else cnegBv cMag dVal cq.toNat hdMagPos hcNeg01 hqTrim hElse),
        div_sep_dp_cq_out hm6⟩
    · intro Jscf hJscf; sym =>
        fsteps
        · ftactic => {
  rename_i hc0; have hremNe : cMag % dVal ≠ 0 := fun h0 => hc (hcrIff.mpr h0)
  apply wp_call_of_spec; apply hAddOne
  dsimp only [bnAddOneSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨t0C, t1C, array64 ocP ocSl ⋆ array64 mPtr ms2 ⋆ array64 dSlot dXs ⋆
      array64 tmp3P t3 ⋆ Goc ⋆ R, by wnf_omega, by wnf_omega, by wnf_omega,
    div_sep_dp_add hmOc, ?_⟩
  intro t1' m6 ht1' htnLe hsumVal hm6; let tn := limbLenNat (limbsVal (t0C.take cq.toNat) + 1)
  have htnLe' : tn ≤ t1C.length := htnLe
  have htnBv : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by wnf_omega)]
  clear hmOc; sym =>
    fsteps
    · ftactic =>
        exact hFail fs3 t0C t1' t3 m6 h3L ht0CL (by wnf_omega) ht3L
          (by rw [hOcOut]; exact div_sep_dp_addf hm6)
    · ftactic => {
  rename_i m7 o1 o1Eq ho1 hm7 m8 o2 o2Eq ho2 hm8
  have htnMl : tn ≤ c.maxLimbs := by rw [← htnBv, ← hmlBv]; wnf_omega
  have ho2Eq : o2 = 0#64 :: BitVec.ofNat 64 tn :: ocSl.drop 2 := by
    rw [o2Eq, o1Eq]; exact list_set01_eq ocSl 0#64 _
      (by simp only [ocSl, List.length_take, List.length_drop]; wnf_omega)
  rw [ho2Eq] at hm8; clear hm7 hm6
  refine bn_copy_into_slot_wp (body := ocSl.drop 2) hCopy (by
    rw [List.length_drop, htnBv]; simp only [ocSl, List.length_take, List.length_drop]; wnf_omega)
    (by rw [htnBv]; wnf_omega)
    (div_sep_dp_addcp hm8) fun m9 hm9 => ?_
  rw [htnBv] at hm9
  have ⟨ho'Wf, ho'Dec⟩ := sbnSlotWf_of_trimmed_copy 0#64 t1' (ocSl.drop 2) c.maxLimbs tn c.hml64
    htnMl (by wnf_omega) (by simp only [ocSl, List.length_take, List.length_drop]; wnf_omega)
    (Or.inl rfl) (fun _ => rfl) (by rw [hsumVal])
  have hocLen : ocSl.length = c.ss := by
    simp only [ocSl, List.length_take, List.length_drop]; wnf_omega
  refine hJinner m9 ⟨_, t1',
    (by simp only [List.length_cons, List.length_append,
          List.length_take_of_le (show tn ≤ t1'.length by wnf_omega),
          List.length_drop, hocLen]
        wnf_omega),
    by wnf_omega, ho'Wf, ?_, div_sep_dp_addok hm9⟩
  rw [ho'Dec, hsumVal, hc0]; simp only [↓reduceIte]
  change Int.ofNat (limbsVal (t0C.take cq.toNat) + 1) = _
  rw [ht0Val]; exact sbn_ceil_div_int_add1 cMag dVal hdMagPos hremNe } }
        · ftactic => exact hJscf m5 ⟨rfl, Or.inr (hcrIff.mp hc)⟩
        · ftactic => exact hJscf m5 ⟨rfl, Or.inl (bv64_eq1 hcNeg01 hc)⟩ }
    · refine wp_join_unit _ _ PostEnd (fun mE h => hJend mE h) ?_
      intro Jend1 hJend1; refine wp_eq_imm_jnz (fun hsk1 => ?_) (fun hskNe1 => ?_)
      · sym =>
          fsteps_nogrp
          · ftactic => exact hFail fsV t0C t1C t3 mC hfsVL ht0CL ht1CL ht3L hmCRe
          · ftactic => {
  rename_i m3 fs1 fs1Eq hfs1L hm3 m4 fs2 fs2Eq hfs2L hm4 m5 fs3 fs3Eq hfs3L hm5
  have hcr0 : cr = 0#64 := hc
  have hfs3Eq : fs3 = ((fsV.set (c.nFacts * c.fstr) 1#64).set (c.nFacts * c.fstr + 1) 0#64).set
      (c.nFacts * c.fstr + 2) 0#64 := by rw [fs3Eq, fs2Eq, fs1Eq, hdbBv]
  have ⟨h3L, h3Lt, h3K, h3Div, h3V⟩ := ceildiv_set_hdr_v c fs0 fsV 1#64 srcId dVal hfsVL
    (by wnf_omega) hLtV hDoneV
  rw [← hfs3Eq] at h3L h3Lt h3K h3Div h3V
  obtain ⟨Goc, hOcOut, hOcIn⟩ := bn_slice1_ex facts ocP fs3 ocOff c.ss (by wnf_omega) hocPtr
  let ocSl := (fs3.drop ocOff).take c.ss
  have hmOc : (array64 ocP ocSl ⋆ array64 tmp t0C ⋆ (array64 mPtr ms2 ⋆
      array64 tmp1P t1C ⋆ array64 dSlot dXs ⋆ array64 tmp3P t3 ⋆ Goc ⋆ R)) m5 := by
    rw [hOcOut] at hm5; clear hm3 hm4 hmCRe; exact div_sep_dp_k1oc hm5
  clear hm3 hm4 hm5 hmCRe
  refine lia_ceildiv_bn_write_oc_cq hCopy rfl c.hml64 hcqLe
    (by simp only [ocSl, List.length_take, List.length_drop]; wnf_omega) (by wnf_omega)
    hcNeg01 (by rw [ht0Val]; exact hqTrim) hmOc fun ocSl' m6 ho'L ho'Wf ho'Dec hm6 => ?_
  have ho'L' : ocSl'.length = c.ss := by
    simp only [ocSl, List.length_take, List.length_drop] at ho'L; wnf_omega
  let fsE := fs3.take ocOff ++ ocSl' ++ fs3.drop (ocOff + c.ss)
  have ⟨hEL, hELt, hEK, hEWf, _, hEOc, hEV⟩ := ceildiv_splice_gen c fs0 fs3 ocSl' 1#64 srcId dVal
    h3L (by wnf_omega) h3Lt h3K h3Div h3V ho'L' ho'Wf
  rw [ho'Dec, ht0Val] at hEOc
  refine hJend1 m6 ⟨fsE, t0C, t1C, t3, hEL, ht0CL, ht1CL, ht3L,
    by dsimp only [fsE]; rw [← hOcIn ocSl' ho'L']; exact div_sep_dp_k1done hm6, hELt, hEWf,
    fun ctx hsrc => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr c.cap
      c.astr).ceildiv_rule_holds ctx fs0 fsE srcId c.nFacts (Int.ofNat dVal) hdIntPos hsrc
      (by rw [hskEq] at hsk1; unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
          rw [hEK, hsk1]; rfl)
      (fun v hv => by
        have hv' : v < c.nVars := hv
        unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv',
          Option.map_some, Option.getD_some]
        exact hEV v hv')
      (Or.inr (Or.inl ⟨by rw [hskEq] at hsk1; unfold GrindScalarCoeff.bigNum decodeBnFact
                          dsimp only; rw [hsk1]; rfl,
        by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hcsDec', hEOc]
           exact sbn_exact_div_trimmed cnegBv cMag dVal cq.toNat hcNeg01 hqTrim
             (hcrIff.mp hcr0)⟩))⟩ }
      · have hsk2 : (fs0.getD (srcId * c.fstr) 0#64).toNat = 2 := by
          rw [← hskEq]
          have : skind.toNat ≠ 0 := fun h => hskNe0 (BitVec.eq_of_toNat_eq h)
          have : skind.toNat ≠ 1 := fun h => hskNe1 (BitVec.eq_of_toNat_eq h)
          omega
        refine lia_ceildiv_bn_kind2 hTrim hCopy hDivMod c
          (facts := facts) (tmp := tmp) (tmp1 := tmp1P) (dSlot := dSlot) (tsBv := tsBv)
          (ocPtr := ocP) (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
          (cneg := cnegBv) (cq := cq) (cr := cr)
          (t0 := t0C) (t1 := t1C) (dXs := dXs) (t3 := t3)
          (R := array64 mPtr ms2 ⋆ R) hsbBv hdbBv hocPtr hsrcLt hnfLt hfs0L
          hfsVL ht0CL ht1CL hdL ht3L hdnPos hdnLe hdMsb hdVal hcqLe hcNeg01 ht0Val
          hqTrim hcrIff hLtV (hfWfAll srcId hsrcLt) hDoneV (div_sep_dp_k2in hmCRe)
          (fun fs' t0' t1' t3' m' hfl h0 h1 h3 hm' => hFail fs' t0' t1' t3' m' hfl h0
            h1 h3 (div_sep_dp_k2back hm'))
          fun fsE t0E t1E t3E mE hEL ht0E ht1E ht3E hmE hELt hEK hEWf hDivPos hDivEq hConstEq hEV =>
            hJend1 mE ⟨fsE, t0E, t1E, t3E, hEL, ht0E, ht1E, ht3E, div_sep_dp_k2back hmE,
              hELt, hEWf,
              fun ctx hsrc => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr
                c.cap c.astr).ceildiv_rule_holds ctx fs0 fsE srcId c.nFacts (Int.ofNat dVal)
                hdIntPos hsrc
                (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hEK, hsk2]; rfl)
                (fun v hv => by
                  have hv' : v < c.nVars := hv
                  unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv',
                    Option.map_some, Option.getD_some]
                  exact hEV v hv')
                (Or.inr (Or.inr ⟨by unfold GrindScalarCoeff.bigNum decodeBnFact; exact hsk2,
                  by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                     rw [hcsDec']; exact hConstEq,
                  by unfold GrindScalarCoeff.bigNum decodeBnFact; exact hDivEq,
                  by unfold GrindScalarCoeff.bigNum decodeBnFact; exact hDivPos⟩))⟩

private theorem lia_ceildiv_bn_after_kind {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (c : DivCfg)
    {mPtr facts tmp tmp1P dSlot tsBv nVarsBv nfBv maxLimbsBv ssBv sbaseBv dbaseBv dnBv skind :
      BitVec 64}
    {ms0 ms2 fs0 t0 t1 dXs t3 : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {srcId dVal : Nat}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts) (hmlBv : maxLimbsBv.toNat = c.maxLimbs)
    (hssBv : ssBv.toNat = c.ss) (hsbBv : sbaseBv.toNat = srcId * c.fstr)
    (hdbBv : dbaseBv.toNat = c.nFacts * c.fstr)
    (hskEq : skind = fs0.getD (srcId * c.fstr) 0#64) (hskLe : skind.toNat ≤ 2)
    (hsrcLt : srcId < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hms0L : ms0.length = 16) (hms2L : ms2.length = 16)
    (hms2Pres : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms0.getD k 0#64)
    (hfs0L : fs0.length = c.maxFacts * c.fstr)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr)
    (hdL : dXs.length = c.tstr) (ht3L : t3.length = c.tstr)
    (hdnBv : dnBv = dXs.getD 1 0#64) (hdnPos : 0 < dnBv.toNat) (hdnLe : dnBv.toNat ≤ c.maxLimbs)
    (hdMsb : (dXs.drop 2)[dnBv.toNat - 1]! ≠ 0#64)
    (hdVal : limbsVal ((dXs.drop 2).take dnBv.toNat) = dVal) (hdMagPos : 0 < dVal)
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs0 c.nVars c.maxLimbs c.ss c.fstr i)
    (hm2 : (array64 mPtr ms2 ⋆ array64 facts fs0 ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R) m2)
    (hFail : ∀ (fs' t0' t1' t3' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs0.length → t0'.length = c.tstr → t1'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms2 ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms3 fsE t0E t1E t3E : List (BitVec 64)) (mF : Mem 64),
      ms3.length = 16 → fsE.length = fs0.length →
      t0E.length = c.tstr → t1E.length = c.tstr → t3E.length = c.tstr →
      (array64 mPtr ms3 ⋆ array64 facts fsE ⋆ array64 tmp t0E ⋆ array64 tmp1P t1E ⋆
        array64 dSlot dXs ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3E ⋆ R) mF →
      BnMetaSameCfg ms0 ms3 → ms3.getD 3 0#64 = ms0.getD 3 0#64 →
      (ms3.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms3.getD 10 0#64 = ms2.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs0 c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (decodeBnFact fs0 c.nVars c.ss c.fstr srcId).holds ctx →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
        Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
          (eSlotV facts sbaseBv ssBv pv.fst fun asPtr =>
          eSlotV facts dbaseBv ssBv pv.fst fun osPtr =>
          eIdx asPtr 1#64 fun anA => Expr.load i64 (.var anA) fun an =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 => Expr.jump Jv.fst (.var pv1.fst, ()))
            Blocks.nil) fun Jif =>
            Expr.let_ (opCmp .eq (.var an) (.imm 0)) fun pAn0 => Expr.jnz (.var pAn0.fst)
              (eStoreAt osPtr (.imm 0) (.imm 0) <| eStoreAt osPtr (.imm 1) (.imm 0) <|
                Expr.jump Jif.fst ())
              (eIdx asPtr 2#64 fun a2 => eIdx dSlot 2#64 fun d2 =>
              Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                (.var a2, .var an, .var d2, .var dnBv, .var tmp, .var tmp1P, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp1P, .var dnBv, ()) fun rRem => eJnzNe0 rRem.fst <|
              Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (.var tmp, .var an, ()) fun qn => eIdx osPtr 0#64 fun o0 =>
              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pNg =>
                Expr.store (t := i64) (.var pNg.fst) (.var o0) <|
                eStoreAt osPtr (.imm 1) (.var qn.fst) <| eIdx osPtr 2#64 fun o2 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (.var o2, .var tmp, .var qn.fst, ()) fun _ => Expr.jump Jif.fst ()) Blocks.nil)
                fun Jng => Expr.let_ (opCmp .eq (.var qn.fst) (.imm 0)) fun pQn0 =>
                Expr.jnz (.var pQn0.fst) (Expr.jump Jng.fst (.imm 0, ()))
                  (eIdx asPtr 0#64 fun a0 => Expr.load i64 (.var a0) fun aNeg =>
                   Expr.jump Jng.fst (.var aNeg, ()))))
          (eSlotC facts sbaseBv ssBv fun cs =>
           eSlotD facts dbaseBv fun p4 =>
           Expr.let_ (opMul (.var ssBv) (.imm 8)) fun p5 =>
           Expr.let_ (opAdd (.var p4) (.var p5.fst)) fun oc =>
           eIdx cs 0#64 fun c0A => Expr.load i64 (.var c0A) fun cneg =>
           eIdx cs 1#64 fun c1A => Expr.load i64 (.var c1A) fun cn =>
           Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pCqCr =>
             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               eIdx mPtr 1#64 fun m1 => Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
               Expr.store (t := i64) (.var nf1.fst) (.var m1) (Expr.ret (.imm (t := i64) 1, ())))
               Blocks.nil) fun Jend =>
               Expr.let_ (opCmp .eq (.var skind) (.imm 0)) fun pSk0 => Expr.jnz (.var pSk0.fst)
                 (eStoreAt facts (.var dbaseBv) (.imm 0) <|
                  Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
                    eStoreAt facts (.var d1.fst) (.imm 0) <|
                  Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
                    eStoreAt facts (.var d2.fst) (.imm 0) <|
                  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                    Expr.jump Jend.fst ()) Blocks.nil)
                    fun Jinner =>
                    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                      eIdx oc.fst 0#64 fun o0 => eWriteOcCq oc.fst tmp pCqCr.fst cneg o0
                        (Expr.jump Jinner.fst ()))
                      Blocks.nil) fun Jscf =>
                      Expr.let_ (opCmp .eq (.var cneg) (.imm 0)) fun pC0 =>
                      Expr.jnz (.var pC0.fst)
                        (Expr.let_ (opCmp .ne (.var pCqCr.snd.fst) (.imm 0)) fun pCr =>
                         Expr.jnz (.var pCr.fst)
                           (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
                             (.var tmp, .var pCqCr.fst, .var tmp1P, ()) fun q1 =>
                            Expr.let_ (opCmp .ugt (.var q1.fst) (.var maxLimbsBv)) fun pOv =>
                            Expr.jnz (.var pOv.fst) eDivRet0
                              (eStoreAt oc.fst (.imm 0) (.imm 0) <|
                                eStoreAt oc.fst (.imm 1) (.var q1.fst) <|
                               eIdx oc.fst 2#64 fun o2 => Expr.call (as := [i64, i64, i64]) (bs :=
                                 []) "bn_copy"
                                 (.var o2, .var tmp1P, .var q1.fst, ()) fun _ =>
                                   Expr.jump Jinner.fst ()))
                           (Expr.jump Jscf.fst ()))
                        (Expr.jump Jscf.fst ()))
                 (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                   Expr.jump Jend.fst ()) Blocks.nil)
                   fun Jend1 =>
                   Expr.let_ (opCmp .eq (.var skind) (.imm 1)) fun pSk1 => Expr.jnz (.var pSk1.fst)
                     (eJnzNe0 pCqCr.snd.fst <| eStoreAt facts (.var dbaseBv) (.imm 1) <|
                      Expr.let_ (opAdd (.var dbaseBv) (.imm 1)) fun d1 =>
                        eStoreAt facts (.var d1.fst) (.imm 0) <|
                      Expr.let_ (opAdd (.var dbaseBv) (.imm 2)) fun d2 =>
                        eStoreAt facts (.var d2.fst) (.imm 0) <|
                      eIdx oc.fst 0#64 fun o0 => eWriteOcCq oc.fst tmp pCqCr.fst cneg o0
                        (Expr.jump Jend1.fst ()))
                     (eJnzNe0 pCqCr.snd.fst <| eSlotD facts sbaseBv fun sdiv =>
                      eIdx sdiv 1#64 fun sdnA => Expr.load i64 (.var sdnA) fun sdn =>
                      eIdx sdiv 0#64 fun sd0A => Expr.load i64 (.var sd0A) fun sd0 =>
                      Expr.let_ (opCmp .ne (.var sd0) (.imm 0)) fun pSd0 =>
                        Expr.jnz (.var pSd0.fst) eDivRet0
                      (eJnz0 sdn <| eIdx sdiv 2#64 fun sd2 => eIdx dSlot 2#64 fun d2 =>
                       eTmp3 tmp tsBv fun tmp3 =>
                       Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                         (.var sd2, .var sdn, .var d2, .var dnBv, .var tmp1P, .var tmp3,
                           ()) fun _ =>
                       eTmp3 tmp tsBv fun tmp3' =>
                       Expr.call (as := [i64, i64]) (bs :=
                         [i64]) "bn_trim" (.var tmp3', .var dnBv, ()) fun rRem =>
                       eJnzNe0 rRem.fst <|
                       Expr.call (as := [i64, i64]) (bs :=
                         [i64]) "bn_trim" (.var tmp1P, .var sdn, ()) fun ndn =>
                       eJnz0 ndn.fst <| eStoreAt facts (.var dbaseBv) (.imm 2) <|
                       eSlotD facts dbaseBv fun odiv => eStoreAt odiv (.imm 0) (.imm 0) <|
                       eStoreAt odiv (.imm 1) (.var ndn.fst) <|
                       eIdx odiv 2#64 fun od2 => Expr.call (as := [i64, i64, i64]) (bs :=
                         []) "bn_copy"
                         (.var od2, .var tmp1P, .var ndn.fst, ()) fun _ =>
                       eIdx oc.fst 0#64 fun o0 => eWriteOcCq oc.fst tmp pCqCr.fst cneg o0
                         (Expr.jump Jend1.fst ())))))
             Blocks.nil) fun Jcn =>
             Expr.let_ (opCmp .ugt (.var cn) (.imm 0)) fun pGt => Expr.jnz (.var pGt.fst)
               (eIdx cs 2#64 fun c2 => eIdx dSlot 2#64 fun d2 =>
                Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                  (.var c2, .var cn, .var d2, .var dnBv, .var tmp, .var tmp1P, ()) fun _ =>
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp, .var cn, ()) fun cq =>
                Expr.call (as := [i64, i64]) (bs :=
                  [i64]) "bn_trim" (.var tmp1P, .var dnBv, ()) fun cr =>
                Expr.jump Jcn.fst (.var cq.fst, .var cr.fst, ()))
               (Expr.jump Jcn.fst (.imm 0, .imm 0, ())))) Blocks.nil)
        fun Jv => Expr.jump Jv.fst (.imm 0, ())) m2 := by
  refine lia_ceildiv_bn_v_loop hTrim hCopy hDivMod c
    (facts := facts) (tmp0 := tmp) (tmp1 := tmp1P) (dSlot := dSlot)
    (nVarsBv := nVarsBv) (ssBv := ssBv) (sbaseBv := sbaseBv) (dbaseBv := dbaseBv)
    (t0 := t0) (t1 := t1) (dXs := dXs) (dnBv := dnBv) (dVal := dVal)
    (R := array64 mPtr ms2 ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R)
    hnvBv hssBv hsbBv hdbBv hsrcLt hnfLt hfs0L ht0L ht1L hdL hdnBv hdnPos hdnLe hdMsb hdVal
    (hfWfAll srcId hsrcLt) (div_sep_wp_vl hm2)
    (fun fs' t0' t1' m' hfl h0 h1 hm' =>
      hFail fs' t0' t1' t3 m' hfl h0 h1 ht3L (div_sep_wp_vl_back hm')) ?_
  intro fsV t0V t1V mV hfsVL ht0VL ht1VL hmV hLtV hDoneV
  clear hm2
  refine lia_ceildiv_bn_const_div hTrim hDivMod c
    (facts := facts) (tmp := tmp) (tmp1P := tmp1P) (dSlot := dSlot)
    (ssBv := ssBv) (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
    (fs0 := fs0) (fsV := fsV) (t0V := t0V) (t1V := t1V) (dXs := dXs)
    (R := array64 mPtr ms2 ⋆ array64 (tmp + (3#64 * tsBv) * 8#64) t3 ⋆ R)
    hssBv hsbBv hdbBv hsrcLt hnfLt hfs0L hfsVL ht0VL ht1VL hdL hdnPos hdnLe hdMsb hdVal
    hLtV (hfWfAll srcId hsrcLt) hmV ?_
  intro ocP cnegBv cq cr t0C t1C mC cMag hocPtr hcNeg01 hcsDec' ht0CL ht1CL hcqLe ht0Val
    hqTrim hcrIff hmCRe
  clear hmV
  refine lia_ceildiv_bn_dispatch hTrim hCopy hAddOne hDivMod c
    (mPtr := mPtr) (facts := facts) (tmp := tmp) (tmp1P := tmp1P) (dSlot := dSlot)
    (tsBv := tsBv) (ocP := ocP) (nfBv := nfBv) (maxLimbsBv := maxLimbsBv)
    (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
    (skind := skind) (cnegBv := cnegBv) (cq := cq) (cr := cr)
    (ms0 := ms0) (ms2 := ms2) (fs0 := fs0) (fsV := fsV) (t0C := t0C) (t1C := t1C) (dXs := dXs)
    (t3 := t3) (R := R)
    hnfBv hnfEq hmlBv hsbBv hdbBv hocPtr hskEq hskLe hsrcLt hnfLt hms0L hms2L hms2Pres
    hfs0L hfsVL ht0CL ht1CL hdL ht3L hdnPos hdnLe hdMsb hdVal hdMagPos hcqLe hcNeg01 ht0Val
    hqTrim hcrIff hcsDec' hLtV hfWfAll hDoneV (div_sep_wp_vl_back hmCRe) hFail hOk

/-- WP soundness of `lia_ceildiv_bn(cert, cwords, meta, facts, tmp)`. -/
public theorem lia_ceildiv_bn_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) :
    ∀ xs m Q X, liaCeilDivBnSpec xs m Q X → Func.wp Γ lia_ceildiv_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, ts, R, hcw, hcsLt, hCfg, hnfLe, hoffLe, hfsL, htsL, hfWfAll, hm, hQ⟩
  have hmsL : ms.length = 16 := hCfg.1
  obtain ⟨c, hcnv, hcnf, hcmf, hcml, hcss, hcfstr, hccap, _⟩ := exists_divCfg ms hCfg
  let off0 := (ms.getD 10 0#64).toNat
  have ⟨hms0, hms0', hms1, hms2, hms5, hms6, hms7, hms8, hms10⟩ := bn_meta_idx ms hmsL
  have hoffLt58 : (ms[80 / 8]'(by omega)).toNat < 2 ^ 58 := by rw [hms10]; omega
  have hFail0 : ∀ (ms' fs' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp ts' ⋆ R) m' →
      Q (0#64, ()) m' := fun ms' fs' ts' m' hml hfl htl hm' =>
    hQ 0#64 ms' fs' ts' m' (Or.inl rfl) hml hfl htl hm' (fun h => absurd h (by decide))
  change BitVec 64 at cert cwords mPtr facts tmp
  unfold Func.wp lia_ceildiv_bn_body; sym =>
    fsteps
    · ftactic => exact hFail0 ms fs ts m hmsL rfl rfl hm
    · ftactic => exact hFail0 ms fs ts m hmsL rfl rfl hm
    · ftactic =>
        rename_i m1 ms1 ms1Eq hms1L hm1
        exact hFail0 ms1 fs ts m1 (by wnf_omega) rfl rfl (by clear hm; exact div_sep_wp_fail1 hm1)
    · ftactic => {
  rename_i hnfH hoffH m1 ms1 ms1Eq hms1L hm1
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hmlTstr; have := c.htstrLe
  have := c.h2ssLe; have := c.hmf; have := c.htstr
  have hnfLt : c.nFacts < c.maxFacts := by rw [hms1, hms2] at hnfH; wnf_omega
  have hm10Lt : 10 < ms.length := by wnf_omega
  have hms10Nat : (ms[10]'hm10Lt).toNat = off0 := congrArg BitVec.toNat hms10
  have hoffLt : off0 < cs.length := by rw [hms10, hcw] at hoffH; dsimp only [off0]; wnf_omega
  let srcIdBv := cs[off0]'(by wnf_omega); let srcId := srcIdBv.toNat
  have hsrcM : ∀ h, cs[(ms[10]'hm10Lt).toNat]'h = srcIdBv := fun _ => by congr 1
  have hsrcLt : srcId < c.nFacts := by
    have h := hc; rw [hsrcM (by rw [hms10Nat]; exact hoffLt), hms1, ← hcnf] at h
    dsimp only [srcId, srcIdBv] at h ⊢; omega
  have hms1Eq' : ms1 = ms.set 10 (ms.getD 10 0#64 + 1#64) := by rw [ms1Eq, hms10]
  have ⟨hms1Pres, hms1Off⟩ := meta_set10_props ms 1 (by decide) hmsL (by wnf_omega)
  rw [← hms1Eq'] at hms1Pres hms1Off
  rw [hms0, hms1, hms5, hms6, hms7, hms8]; simp only [hsrcM]; let capBv := ms.getD 8 0#64
  obtain ⟨t0, t1, t2, t3, t4, t5, ht0L, ht1L, ht2L, ht3L, ht4L, ht5L, hTmpSp⟩ :=
    bn_tmp_split6_ptrs tmp capBv ts c.cap hccap.symm c.hcapLe (by rw [htsL, ← hccap])
  let tmp1P := tmp + (capBv + 2#64) * 8#64
  let dSlot0 := tmp + (2#64 * (capBv + 2#64)) * 8#64
  let tmp3P := tmp + (3#64 * (capBv + 2#64)) * 8#64
  let T45 : Mem 64 → Prop := array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) t4 ⋆
    array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) t5 ⋆ R
  have hRejoin : ∀ (ms' fs' t0' t1' d' t3' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = c.tstr → t1'.length = c.tstr → d'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot0 d' ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3' ⋆
        (array64 cert cs ⋆ T45)) m' →
      ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp ts' ⋆ R) m' :=
    fun ms' fs' t0' t1' d' t3' m' h0 h1 h2 h3 hm' => by
      dsimp only [T45, tmp1P, dSlot0] at hm'
      obtain ⟨ts', hts', hm''⟩ := bn_tmp_rejoin6_ptrs tmp capBv t0' t1' d' t3' t4 t5 c.cap ts.length
        (m := m') hccap.symm c.hcapLe (by rw [htsL, ← hccap])
        (by wnf_omega) (by wnf_omega) (by wnf_omega) (by wnf_omega) ht4L ht5L
        (F := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ R)
        (div_sep_wp_rejoin hm')
      exact ⟨ts', hts', by clear hm'; exact div_sep_wp_rejoin_out hm''⟩
  have hFailT : ∀ (ms' fs' t0' t1' d' t3' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → t0'.length = c.tstr → t1'.length = c.tstr →
      d'.length = c.tstr → t3'.length = c.tstr →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp t0' ⋆ array64 tmp1P t1' ⋆
        array64 dSlot0 d' ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3' ⋆
        (array64 cert cs ⋆ T45)) m' → Q (0#64, ()) m' :=
    fun ms' fs' t0' t1' d' t3' m' hml hfl h0 h1 h2 h3 hm' => by
      obtain ⟨ts', hts', hm''⟩ := hRejoin ms' fs' t0' t1' d' t3' m' h0 h1 h2 h3 hm'
      exact hFail0 ms' fs' ts' m' hml hfl hts' hm''
  dsimp only [dSlot0] at hRejoin hFailT
  generalize tmp + (2#64 * (capBv + 2#64)) * 8#64 = dSlot at hTmpSp hRejoin hFailT ⊢
  apply wp_call_of_spec; apply hRead
  dsimp only [sbnReadSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨cs, ms1, t2, array64 facts fs ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆ array64 tmp3P t3 ⋆
      T45, hcw, hcsLt, by wnf_omega, by wnf_omega, by rw [← hcml]; exact c.hml1,
      by rw [← hcml]; exact c.hml64,
      by wnf_omega, by wnf_omega,
      by rw [hTmpSp] at hm1; dsimp only [T45]; clear hm; exact div_sep_wp_read hm1, ?_⟩
  clear hm hm1; intro r1 ms2 dXs m2 hr1 hms2L hdL hm2 hRdOk
  have hm2Re : (array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
      (array64 cert cs ⋆ T45)) m2 := by
    dsimp only [tmp3P, T45] at hm2 ⊢; exact div_sep_wp_read_out hm2
  have ht0LC : t0.length = c.tstr := ht0L.trans c.htstr.symm
  have ht1LC : t1.length = c.tstr := ht1L.trans c.htstr.symm
  have hdLC : dXs.length = c.tstr := hdL.trans (ht2L.trans c.htstr.symm)
  have ht3LC : t3.length = c.tstr := ht3L.trans c.htstr.symm
  have fail2 := hFailT ms2 fs t0 t1 dXs t3 m2 hms2L rfl ht0LC ht1LC hdLC ht3LC hm2Re
  have ⟨hd0, hd0', hd1⟩ := slot_idx01 dXs (by wnf_omega); clear hm2; sym =>
    fsteps
    · ftactic => exact fail2
    · ftactic => exact fail2
    · ftactic => exact fail2
    · ftactic => {
  rename_i hr1Ne hd0Z; have ⟨hms2P1, hoff2Gt, hoff2Le, hdWf⟩ := hRdOk (bv64_eq1 hr1 hr1Ne)
  rw [← hcml] at hdWf
  have hms2Pres : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms.getD k 0#64 :=
    fun k hk h10 => (hms2P1 k hk h10).trans (hms1Pres k hk h10)
  have hdnPos : 0 < (dXs.getD 1 0#64).toNat := by rw [hd1] at hc; exact bv64_toNat_pos_of_ne hc
  have ⟨_, hdnLe, _, _, _, _⟩ := decodeSbnAt_eq_of_wf dXs c.maxLimbs hdWf
  have ⟨hdMsb, hdMagPos, _⟩ := sbnSlot_msb_nz dXs c.maxLimbs hdWf hdnPos
  let dnBv := dXs.getD 1 0#64; let dVal := limbsVal ((dXs.drop 2).take dnBv.toNat)
  have hfsLC : fs.length = c.maxFacts * c.fstr := by rw [hfsL, ← hcmf, ← hcfstr]
  have ⟨hsbBv, hsbLt, hsbBnd⟩ := bn_fact_base_bounds srcIdBv (ms.getD 7 0#64) c fs.length
    hcfstr.symm (by wnf_omega) hfsLC
  have ⟨hdbBv, hdbLt, hdbBnd⟩ := bn_fact_base_bounds (ms.getD 1 0#64) (ms.getD 7 0#64) c fs.length
    hcfstr.symm (by wnf_omega) hfsLC
  rw [← hcnf] at hdbBv hdbLt hdbBnd
  generalize hsbase : srcIdBv * ms.getD 7 0#64 = sbaseBv at hsbBv ⊢
  generalize hdbase : ms.getD 1 0#64 * ms.getD 7 0#64 = dbaseBv at hdbBv ⊢
  have hsrcLtFs : srcId * c.fstr < fs.length := by dsimp only [srcId]; wnf_omega
  refine wp_load_array64_at (p := facts) (idxBv := sbaseBv) (xs := fs) (idx := srcId * c.fstr)
    (R := array64 mPtr ms2 ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 dSlot dXs ⋆ array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
      (array64 cert cs ⋆ T45))
    hsbBv hsrcLtFs hsbLt (sep_cast hm2Re (by ac_rfl)) ?_
  refine wp_ugt_imm_jnz (fun _ => fail2) (fun hskLe => ?_)
  change (fs.getD (srcId * c.fstr) 0#64).toNat ≤ 2 at hskLe
  have hfWfAllC : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i := by
    rw [hcnv, hcnf, hcml, hcss, hcfstr]; exact hfWfAll
  rw [hd1]
  refine lia_ceildiv_bn_after_kind hTrim hCopy hAddOne hDivMod c
    (mPtr := mPtr) (facts := facts) (tmp := tmp) (tmp1P := tmp1P) (dSlot := dSlot)
    (tsBv := capBv + 2#64) (nVarsBv := ms.getD 0 0#64) (nfBv := ms.getD 1 0#64)
    (maxLimbsBv := ms.getD 5 0#64) (ssBv := ms.getD 6 0#64)
    (sbaseBv := sbaseBv) (dbaseBv := dbaseBv) (dnBv := dnBv)
    (skind := fs.getD (srcId * c.fstr) 0#64)
    (ms0 := ms) (ms2 := ms2) (fs0 := fs) (t0 := t0) (t1 := t1) (dXs := dXs) (t3 := t3)
    (R := array64 cert cs ⋆ T45)
    hcnv.symm rfl hcnf.symm hcml.symm hcss.symm hsbBv hdbBv rfl hskLe hsrcLt hnfLt
    hmsL hms2L hms2Pres hfsLC ht0LC ht1LC hdLC ht3LC rfl hdnPos hdnLe hdMsb rfl hdMagPos
    hfWfAllC hm2Re
    (fun fs' t0' t1' t3' m' hfl h0 h1 h3 hm' =>
      hFailT ms2 fs' t0' t1' dXs t3' m' hms2L hfl h0 h1 hdLC h3 hm')
    (fun ms3 fsE t0E t1E t3E mF hms3L hfsEL ht0EL ht1EL ht3EL hmF hSame hSp hNf hOff3
      hPresDec hPresWf hESnd => by
      have ⟨ts', hts', hmF'⟩ := hRejoin ms3 fsE t0E t1E dXs t3E mF ht0EL ht1EL hdLC ht3EL hmF
      refine hQ 1#64 ms3 fsE ts' mF (Or.inr rfl) hms3L hfsEL hts' hmF'
        fun _ => ⟨hSame, hSp, hNf, by omega, by rw [hOff3]; omega, by rw [hOff3]; exact hoff2Le,
          by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact hPresDec,
          by rw [← hcnv, ← hcnf, ← hcml, ← hcss, ← hcfstr]; exact hPresWf,
          by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact fun ctx hAll =>
            hESnd ctx (hAll srcId hsrcLt)⟩) } }


end LeanQbe.T.Examples.GrindCheckers.Cutsat
