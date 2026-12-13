/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtReuse
public import LeanQbe.T.Examples.Flint.Proofs.CaTrans
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for `ca_exp_single` & `ca_exp` (`Flint/Proofs/CaTransExp.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 45–46 of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Exponential & Inline-BigInt Helpers -/

private theorem bigInt_inline_ashr_one {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hOdd : (h &&& 1#64) ≠ 0#64) :
    (h.sshiftRight ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)).toInt = z := by
  have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
  rw [h1]
  rcases hd with ⟨hInl, rfl⟩ | ⟨_, _, hEv, _⟩
  · unfold isInlineInt at hInl; unfold encodeInline
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by omega) (by omega)]
    rw [Int.shiftRight_eq_div_pow]; simp; omega
  · exact absurd hEv hOdd

private theorem bigInt_inline_lshr_one {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) (hnn : 0 ≤ z) (hOdd : (h &&& 1#64) ≠ 0#64) :
    (h >>> (1 : Nat)).toNat = z.toNat := by
  rcases hd with ⟨hInl, rfl⟩ | ⟨_, _, hEv, _⟩
  · unfold isInlineInt at hInl; unfold encodeInline
    have hNat : (BitVec.ofInt 64 (2 * z + 1)).toNat = 2 * z.toNat + 1 := by
      have h1 : (BitVec.ofInt 64 (2 * z + 1)).toInt = 2 * z + 1 := by
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      rw [BitVec.toInt_eq_toNat_cond] at h1
      split at h1 <;> omega
    have hShr : (BitVec.ofInt 64 (2 * z + 1) >>> (1 : Nat)).toNat =
        (BitVec.ofInt 64 (2 * z + 1)).toNat / 2 := by
      simp [Nat.shiftRight_eq_div_pow]
    rw [hShr, hNat]; omega
  · exact absurd hEv hOdd

private theorem bigInt_denotes_zero_iff_te {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

private theorem caZPow_eq_caComplexZPow (z : CComplex) (m : Int) :
    caZPow z m = caComplexZPow z m := rfl

private theorem caExp_ratio_root_of_unity (hT : CaTransLaws) {zx : CComplex} {q : Rat}
    (hDiv : caComplexDiv zx (0, cPi) = (CReal.ofRat q, 0)) :
    caComplexExp (0, CReal.ofRat (2 * (q.num : Rat) / ((2 * q.den : Nat) : Rat)) * cPi) =
      caComplexExp zx := by
  have hpiNe : ((0 : CReal), cPi) ≠ (0, 0) := fun h => hT.cPi_pos.2 (congrArg Prod.snd h).symm
  have hzx : zx = (0, CReal.ofRat q * cPi) := by
    have h1 := cComplex_cDiv_mul_cancel hpiNe (z := zx)
    rw [hDiv] at h1
    rw [← h1]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  rw [hzx]; congr 1; apply CComplex.ext; · rfl
  dsimp only; congr 1; congr 1
  have hq : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hdNe : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
  rw [Rat.natCast_mul, Rat.div_def, hq, Rat.div_def]; grind

private theorem caExp_of_int_mul_log (hT : CaTransLaws) {zx arg : CComplex} {m : Int}
    (hArgNe : arg ≠ (0, 0))
    (hEq : (caComplexLog arg ≠ (0, 0) →
        caComplexDiv zx (caComplexLog arg) = (CReal.ofRat (m : Rat), 0)) ∧
      (caComplexLog arg = (0, 0) → zx = (0, 0))) :
    caZPow arg m = caComplexExp zx := by
  rw [caZPow_eq_caComplexZPow]
  by_cases hL0 : caComplexLog arg = (0, 0)
  · have hzx0 : zx = (0, 0) := hEq.2 hL0
    have hArg1 : arg = (1, 0) := by
      rw [← hT.caComplexExp_log hArgNe, hL0, hT.caComplexExp_zero]
    rw [hzx0, hArg1, hT.caComplexExp_zero]
    have hpow1 : ∀ n : Nat, caComplexPow ((1 : CReal), (0 : CReal)) n = (1, 0) := fun n => by
      induction n with
      | zero => rfl
      | succ t iht => simp only [caComplexPow, iht, one_cMul_pair]
    have hinv1 : caComplexInv ((1 : CReal), (0 : CReal)) = (1, 0) := by
      rw [caComplexInv_eq]; unfold CComplex.cInv CComplex.normSq
      apply CComplex.ext <;> dsimp only <;> grind
    unfold caComplexZPow; split <;> simp only [hpow1, hinv1]
  · have hDiv := hEq.1 hL0
    have hzx : zx = CComplex.cMul (CReal.ofRat (m : Rat), 0) (caComplexLog arg) := by
      have h1 := cComplex_cDiv_mul_cancel hL0 (z := zx)
      rw [hDiv] at h1; exact h1.symm
    rw [hzx, hT.caComplexExp_mul_int, hT.caComplexExp_log hArgNe]

private theorem caExp_of_int_mul_arg (hT : CaTransLaws) {zx arg : CComplex} {m : Int}
    (hEq : (arg ≠ (0, 0) → caComplexDiv zx arg = (CReal.ofRat (m : Rat), 0)) ∧
      (arg = (0, 0) → zx = (0, 0))) :
    caZPow (caComplexExp arg) m = caComplexExp zx := by
  rw [caZPow_eq_caComplexZPow]
  by_cases hA0 : arg = (0, 0)
  · have hzx0 : zx = (0, 0) := hEq.2 hA0
    rw [hzx0, hA0, hT.caComplexExp_zero]
    have hpow1 : ∀ n : Nat, caComplexPow ((1 : CReal), (0 : CReal)) n = (1, 0) := fun n => by
      induction n with
      | zero => rfl
      | succ t iht => simp only [caComplexPow, iht, one_cMul_pair]
    have hinv1 : caComplexInv ((1 : CReal), (0 : CReal)) = (1, 0) := by
      rw [caComplexInv_eq]; unfold CComplex.cInv CComplex.normSq
      apply CComplex.ext <;> dsimp only <;> grind
    unfold caComplexZPow; split <;> simp only [hpow1, hinv1]
  · have hDiv := hEq.1 hA0
    have hzx : zx = CComplex.cMul (CReal.ofRat (m : Rat), 0) arg := by
      have h1 := cComplex_cDiv_mul_cancel hA0 (z := zx)
      rw [hDiv] at h1; exact h1.symm
    rw [hzx, hT.caComplexExp_mul_int]

private theorem evalMpolyC_take_succ (nv : Nat) (ts : List MpolyTerm) (env : Nat → CComplex)
    {i : Nat} (hi : i < ts.length) :
    evalMpolyC ⟨nv, ts.take (i + 1)⟩ env =
      CComplex.cAdd (evalMpolyC ⟨nv, ts.take i⟩ env)
        (evalMpolyC ⟨nv, [ts[i]'hi]⟩ env) := by
  have hts : ts.take (i + 1) = ts.take i ++ [ts[i]'hi] := List.take_succ_eq_append_getElem hi
  unfold evalMpolyC; rw [hts, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.foldl_cons, List.foldl_nil, zero_cAdd_pair]

private theorem caComplexDiv_add_left {a b d : CComplex} (hd : d ≠ (0, 0)) :
    caComplexDiv (CComplex.cAdd a b) d =
      CComplex.cAdd (caComplexDiv a d) (caComplexDiv b d) := by
  rw [cComplex_cDiv_eq_iff hd]
  have h1 := cComplex_cDiv_mul_cancel hd (z := a)
  have h2 := cComplex_cDiv_mul_cancel hd (z := b)
  let qa := caComplexDiv a d; let qb := caComplexDiv b d
  have hdist : CComplex.cMul (CComplex.cAdd qa qb) d =
      CComplex.cAdd (CComplex.cMul qa d) (CComplex.cMul qb d) := by
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  rw [hdist, h1, h2]

/-! ## 2. Sub-helpers for `ca_exp_single_wp` (Fn 45) -/

private theorem caExpSingle_try_ipi (Γ : Env) (hT : CaTransLaws)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hRoot : Γ.Has "ca_root_of_unity" caRootOfUnityFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr ipi piC ratio : BitVec 64}
    {st : PoolState} {ar ar1 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {J1 : Cont []}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs x)
    (hDenX : caDen cs.toRef x = some zx)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
            CaUnaryPre L st cs resPtr xPtr x R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexExp zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m')
    (hJ1 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
       CaUnaryPre L st' cs' resPtr xPtr x R) m' → J1 () m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_i" (Arg.var ctx, Arg.var ipi, ()) fun r1 =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1)
         (.call (as := [i64, i64]) (bs := [i64]) "ca_pi" (Arg.var ctx, Arg.var piC, ()) fun r2 =>
          .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1)
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
               (Arg.var ctx, Arg.var ipi, Arg.var ipi, Arg.var piC, ()) fun r3 =>
             .let_
               { code := .cmp .ne i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
             .jnz (Arg.var b3.1)
               (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
                  (Arg.var ctx, Arg.var ratio, Arg.var xPtr, Arg.var ipi, ()) fun r4 =>
                .let_
                  { code := .cmp .ne i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                    fun b4 =>
                .jnz (Arg.var b4.1)
                  (.let_ { code := .add i64, args := (Arg.var ratio, Arg.imm 8, ()) } fun pSp =>
                   .load i64 (Arg.var pSp.1) fun ldSp =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldSp, Arg.imm 0, ()) }
                       fun bSp =>
                   .jnz (Arg.var bSp.1)
                     (.load i64 (Arg.var ratio) fun ldFi =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldFi, Arg.imm 0, ()) }
                          fun bFi =>
                      .jnz (Arg.var bFi.1)
                        (.group (sig := [[]])
                          (fun _Ja => Blocks.cons (fun _ => .jump J1 ()) Blocks.nil)
                          fun Ja =>
                          .let_
                            { code := .add i64, args := (Arg.var ratio, Arg.imm 16, ()) } fun pN1 =>
                          .load i64 (Arg.var pN1.1) fun ldN1 =>
                          .let_
                            { code := .and i64, args := (Arg.var ldN1, Arg.imm 1, ()) } fun aN =>
                          .let_
                            { code := .cmp .ne i64 .bool rfl, args :=
                              (Arg.var aN.1, Arg.imm 0, ()) } fun bN =>
                          .jnz (Arg.var bN.1)
                            (.let_
                              { code := .add i64, args := (Arg.var ratio, Arg.imm 24, ()) }
                                fun pD1 =>
                             .load i64 (Arg.var pD1.1) fun ldD1 =>
                             .let_
                               { code := .and i64, args := (Arg.var ldD1, Arg.imm 1, ()) } fun aD =>
                             .let_
                               { code := .cmp .ne i64 .bool rfl, args :=
                                 (Arg.var aD.1, Arg.imm 0, ()) } fun bD =>
                             .jnz (Arg.var bD.1)
                               (.let_
                                 { code := .add i64, args := (Arg.var ratio, Arg.imm 16, ()) }
                                   fun pN2 =>
                                .load i64 (Arg.var pN2.1) fun ldN2 =>
                                .let_
                                  { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) }
                                    fun s1 =>
                                .let_
                                  { code := .ashr i64, args := (Arg.var ldN2, Arg.var s1.1, ()) }
                                    fun pVal =>
                                .let_
                                  { code := .add i64, args := (Arg.var ratio, Arg.imm 24, ()) }
                                    fun pD2 =>
                                .load i64 (Arg.var pD2.1) fun ldD2 =>
                                .let_
                                  { code := .lshr i64, args := (Arg.var ldD2, Arg.imm 1, ()) }
                                    fun qVal =>
                                .let_
                                  { code := .cmp .uge i64 .bool rfl, args :=
                                    (Arg.var qVal.1, Arg.imm 1, ()) } fun bQ1 =>
                                .jnz (Arg.var bQ1.1)
                                  (.let_
                                    { code := .cmp .ule i64 .bool rfl, args :=
                                      (Arg.var qVal.1, Arg.imm 128, ()) } fun bQ2 =>
                                   .jnz (Arg.var bQ2.1)
                                     (.let_
                                       { code := .mul i64, args := (Arg.imm 2, Arg.var qVal.1, ()) }
                                         fun q2 =>
                                      .call (as := [i64, i64, i64, i64])
                                        (bs := [i64]) "ca_root_of_unity"
                                        (Arg.var ctx, Arg.var resPtr, Arg.var pVal.1, Arg.var q2.1,
                                          ()) fun rR =>
                                      .ret (Arg.var rR.1, ()))
                                     (.jump Ja.1 ()))
                                  (.jump Ja.1 ()))
                               (.jump Ja.1 ()))
                            (.jump Ja.1 ()))
                        (.jump J1 ()))
                     (.jump J1 ()))
                  (.jump J1 ()))
               (.jump J1 ()))
            (.jump J1 ()))
         (.jump J1 ())) m0 := by
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, _, hst, har1, by framecalc using hm0,
    fun rc1 st1 ar2 cs1 iE m1 hrc1 hStep1 => ?_⟩
  have hStep02 := CaStep.trans hStep01 hStep1
  dsimp only; refine ⟨fun h11 hwfI _ hDenI hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch _hok1 hbad1; rotate_left; · exact absurd hbad1 (by decide)
    have hm1U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm1 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m1)
    refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar2, cs1, _, hStep02.1, hStep02.2.2.1, by framecalc using hm1U,
      fun rc2 st2 ar3 cs2 piE m2 hrc2 hStep2 => ?_⟩
    have hStep03 := CaStep.trans hStep02 hStep2
    dsimp only; refine ⟨fun h12 hwfPi _ hDenPi hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch _hok2 hbad2; rotate_left; · exact absurd hbad2 (by decide)
      have hcs1Wf : cs1.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ _) m1)).1
      have hm2U := sep_mono (P' := CaUnaryPre L st2 cs2 resPtr xPtr x R)
        (fun _ h => caTrans_unaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1 h)
        (by framecalc using hm2 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m2)
      have hm2I := sep_mono (P' := CaFullAt st2 ipi iE) (fun _ h => CaFullAt.mono hStep2.2.1 h)
        (by framecalc using hm2U : (CaFullAt st1 ipi iE ⋆ _) m2)
      have hMulPre : (CaCtxFullAt L ctx st2 ar3 cs2 ⋆
          CaBinPre L st2 cs2 ipi ipi piC iE piE
            (CaFullAt st2 piC piE ⋆ CaFullSlot ratio ⋆ CaUnaryPre L st2 cs2 resPtr xPtr x R)) m2 :=
              by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm2I :
          (CaCtxFullAt L ctx st2 ar3 cs2 ⋆ (CaFullAt st2 ipi iE ⋆
            (CaFullAt st2 piC piE ⋆ CaFullSlot ratio ⋆ CaUnaryPre L st2 cs2 resPtr xPtr x R))) m2)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
          caFullAt_caReads_to_binPre_self (L := L) (st := st2) (cs := cs2) hO
            (fun _ hR => caFullAt_to_caReads (R := CaFullSlot ratio ⋆
              CaUnaryPre L st2 cs2 resPtr xPtr x R) (by framecalc using hR))⟩
      have hwfI2 := caElemWf_mono_ctx hStep2.2.2.2.2.1 hwfI
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar3, cs2, iE, piE, _, hStep03.1, hStep03.2.2.1, hwfI2, hwfPi, hMulPre,
        fun rc3 st3 ar4 cs3 ipiE m3 hrc3 hStep3 => ?_⟩
      have hStep04 := CaStep.trans hStep03 hStep3
      dsimp only; refine ⟨fun h13 hwfIpi _ hDenIpi _ _ hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch _hok3 hbad3; rotate_left; · exact absurd hbad3 (by decide)
        have hDenIpi' : caDen cs3.toRef ipiE = some (0, cPi) := by
          have h := hDenIpi _ _ (caDen_mono_ctx hcs1Wf hStep2.2.2.2.2.1 hDenI) hDenPi
          rwa [show CComplex.cMul (0, 1) (cPi, 0) = (0, cPi) by
            apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind] at h
        have hm3U := sep_mono (P' := CaUnaryPre L st3 cs3 resPtr xPtr x R)
          (fun _ h => caTrans_unaryPre_mono hStep3.2.1 hStep3.2.2.2.2.1 h)
          (by framecalc using hm3 : (CaUnaryPre L st2 cs2 resPtr xPtr x R ⋆ _) m3)
        have hDivPre : (CaCtxFullAt L ctx st3 ar4 cs3 ⋆
            CaBinPre L st3 cs3 ratio xPtr ipi x ipiE
              (CaFullAt st3 ipi ipiE ⋆ CaFullAt st2 piC piE ⋆
               CaUnaryPre L st3 cs3 resPtr xPtr x R)) m3 :=
          caFullSlot_readable_to_binPre_ctx (by framecalc using hm3U)
            (fun mR hR => by
              obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
                (CaUnaryPre L st3 cs3 resPtr xPtr x R ⋆ _) mR)
              exact CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_caReadable hU))
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st2 piC piE ⋆
              CaUnaryPre L st3 cs3 resPtr xPtr x R) (by framecalc using hR)))
        have hwfX3 := caElemWf_mono_ctx hStep04.2.2.2.2.1 hwfX
        refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar4, cs3, x, ipiE, _, hStep04.1, hStep04.2.2.1, hwfX3, hwfIpi, hDivPre,
          fun rc4 st4 ar5 cs4 rE m4 hrc4 hStep4 => ?_⟩
        have hStep05 := CaStep.trans hStep04 hStep4
        dsimp only; refine ⟨fun h14 hwfR _ _ hDenR _ _ hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch _hok4 hbad4; rotate_left; · exact absurd hbad4 (by decide)
          have hDrop4 : (CaCtxFullAt L ctx st4 ar5 cs4 ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆
              CaFullSlot ratio ⋆ CaUnaryPre L st4 cs4 resPtr xPtr x R) m4 := by
            have s1 := sep_mono (P' := CaFullSlot ipi) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hm4 : (CaFullAt st3 ipi ipiE ⋆ _) m4)
            have s2 := sep_mono (P' := CaFullSlot piC) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using s1 : (CaFullAt st2 piC piE ⋆ _) m4)
            have s3 := sep_mono (P' := CaFullSlot ratio) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using s2 : (CaFullAt st4 ratio rE ⋆ _) m4)
            have s4 := sep_mono (P' := CaUnaryPre L st4 cs4 resPtr xPtr x R)
              (fun _ h => caTrans_unaryPre_mono hStep4.2.1 hStep4.2.2.2.2.1 h)
              (by framecalc using s3 : (CaUnaryPre L st3 cs3 resPtr xPtr x R ⋆ _) m4)
            framecalc using s4
          have hRdR : CaReads st4 m4 ratio rE :=
            caFullAt_to_caReads (R := _) (by framecalc using hm4 : (CaFullAt st4 ratio rE ⋆ _) m4)
          have hcs4Wf : cs4.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hm4 : (CaCtxFullAt L ctx st4 ar5 cs4 ⋆ _) m4)).1
          wp_unfold
          cases rE with
          | special tag =>
            refine ⟨BitVec.ofNat 64 tag, hRdR.2.1, ?_⟩
            fbranch h0 _hNz
            · exfalso; have h1 := congrArg BitVec.toNat h0
              have hPos : 0 < tag := hwfR.1
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfR.2] at h1
              rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1; omega
            · exact hJ1 st4 ar5 cs4 m4 hStep05 hDrop4
          | nf fi _ =>
            refine ⟨0#64, hRdR.2.1, ?_⟩
            fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
            refine ⟨BitVec.ofNat 64 fi, hRdR.1, ?_⟩
            fbranch hfi0 _hfiNz
            · exfalso; have hfiLt : fi < L.fieldCap := Nat.lt_of_lt_of_le hwfR.1 hcs4Wf.2.2.1
              have : L.fieldCap < 2 ^ 24 := hcs4Wf.1.2.2.2.2.2.2.1
              have h1 := congrArg BitVec.toNat hfi0
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
              rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
              subst h1; obtain ⟨_, _, hG⟩ := hwfR.2.1; rw [hcs4Wf.2.2.2.2.1] at hG; cases hG
            · exact hJ1 st4 ar5 cs4 m4 hStep05 hDrop4
          | mpolyQ fi _ _ =>
            refine ⟨0#64, hRdR.2.1, ?_⟩
            fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
            refine ⟨BitVec.ofNat 64 fi, hRdR.1, ?_⟩
            fbranch hfi0 _hfiNz
            · exfalso; obtain ⟨_, _, _, _, _, hG, _⟩ := hwfR
              have hfiLt : fi < L.fieldCap :=
                Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hG).1 hcs4Wf.2.2.1
              have : L.fieldCap < 2 ^ 24 := hcs4Wf.1.2.2.2.2.2.2.1
              have h1 := congrArg BitVec.toNat hfi0
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
              rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
              subst h1; rw [hcs4Wf.2.2.2.2.1] at hG; cases hG
            · exact hJ1 st4 ar5 cs4 m4 hStep05 hDrop4
          | rat q =>
            refine ⟨0#64, hRdR.2.1, ?_⟩
            fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
            refine ⟨0#64, hRdR.1, ?_⟩
            fbranch _hfi0 hbad2; rotate_left; · exact absurd rfl hbad2
            refine wp_join0 (fun mA => m4 = mA)
              (fun _ mA
                hmA =>
                  by
                    cases hmA; simp only
                                 [Blocks.get]; wp_unfold; exact hJ1 st4 ar5 cs4 m4 hStep05 hDrop4)
              (fun Ja hJa => ?_)
            wp_unfold
            obtain ⟨mQ, hSubQ, hn, hd, hQCells, hDenN, hDenD⟩ := hRdR.2.2
            have hldN : loadVal m4 i64 (ratio + 16#64) = some hn :=
              loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells))
            have hldD : loadVal m4 i64 (ratio + 24#64) = some hd := by
              have hv := loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells :
                (cell64 (ratio + 16#64 + 8#64) hd ⋆ _) mQ))
              rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at hv
            refine ⟨hn, hldN, ?_⟩
            fbranch hnOdd _hnEv; rotate_left; · exact hJa m4 rfl
            refine ⟨hd, hldD, ?_⟩
            fbranch hdOdd _hdEv; rotate_left; · exact hJa m4 rfl
            refine ⟨hn, hldN, ?_⟩
            refine ⟨hd, hldD, ?_⟩
            fbranch hqGe1 _hqLt1; rotate_left; · exact hJa m4 rfl
            fbranch hqLe128 _hqGt128; rotate_left; · exact hJa m4 rfl
            -- Call `ca_root_of_unity(ctx, res, p_val, 2 * q_val)`!
            have hpVal :
              (hn.sshiftRight ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)).toInt = q.num :=
              bigInt_inline_ashr_one hDenN hnOdd
            have hqVal : (hd >>> (1 : Nat)).toNat = q.den := by
              have h := bigInt_inline_lshr_one hDenD (by omega) hdOdd
              simpa [BigRat.ofRat] using h
            have hqLe128' : q.den ≤ 128 := by
              rw [← hqVal]; simpa [show (128 : BitVec 64).toNat = 128 from rfl] using hqLe128
            have h2qNat : ((2 : BitVec 64) * (hd >>> (1 : Nat))).toNat = 2 * q.den := by
              rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, hqVal,
                Nat.mod_eq_of_lt (by omega)]
            have hm4Res :=
              sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
              (by framecalc using hDrop4 : (CaUnaryPre L st4 cs4 resPtr xPtr x R ⋆ _) m4)
            refine wp_call_spec hRoot ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st4, ar5, cs4, _, hStep05.1, hStep05.2.2.1,
              by framecalc using hm4Res, fun rcR st5 ar6 cs5 xr m5 hrcR hStepR => ?_⟩
            have hStep06 := CaStep.trans hStep05 hStepR
            dsimp only; refine ⟨fun h1R _ _ hwfRes hscRes hDenRes hm5 => ?_, fun h0R hm5 => ?_⟩
            · subst h1R; wp_unfold
              refine hSucc st5 ar6 cs5 xr _ m5 hStep06 hwfRes hscRes ?_ (by framecalc using hm5)
              have hpiNe : ((0 : CReal), cPi) ≠ (0, 0) := fun h =>
                hT.cPi_pos.2 (congrArg Prod.snd h).symm
              have hEqQ := hDenR _ _ (caDen_mono_ctx hcsWf hStep04.2.2.2.2.1 hDenX) hDenIpi' hpiNe
              have hDivQ : caComplexDiv zx (0, cPi) = (CReal.ofRat q, 0) :=
                Option.some.inj hEqQ.symm
              rw [hpVal, h2qNat, caExp_ratio_root_of_unity hT hDivQ] at hDenRes
              exact hDenRes
            · subst h0R; wp_unfold
              exact hFail st5 ar6 cs5 _ m5 hStep06 (by framecalc using hm5)
        · subst h04; fbranch hbad4 _hok4; · exact absurd rfl hbad4
          wp_unfold
          have s1 := sep_mono (P' := CaFullSlot ipi) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm4 : (CaFullAt st3 ipi ipiE ⋆ _) m4)
          have s2 := sep_mono (P' := CaFullSlot piC) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using s1 : (CaFullAt st2 piC piE ⋆ _) m4)
          have s3 := sep_mono (P' := CaUnaryPre L st4 cs4 resPtr xPtr x R)
            (fun _ h => caTrans_unaryPre_mono hStep4.2.1 hStep4.2.2.2.2.1 h)
            (by framecalc using s2 : (CaUnaryPre L st3 cs3 resPtr xPtr x R ⋆ _) m4)
          exact hJ1 st4 ar5 cs4 m4 hStep05 (by framecalc using s3)
      · subst h03; fbranch hbad3 _hok3; · exact absurd rfl hbad3
        wp_unfold
        have s1 := sep_mono (P' := CaFullSlot piC) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hm3 : (CaFullAt st2 piC piE ⋆ _) m3)
        have s2 := sep_mono (P' := CaUnaryPre L st3 cs3 resPtr xPtr x R)
          (fun _ h => caTrans_unaryPre_mono hStep3.2.1 hStep3.2.2.2.2.1 h)
          (by framecalc using s1 : (CaUnaryPre L st2 cs2 resPtr xPtr x R ⋆ _) m3)
        exact hJ1 st3 ar4 cs3 m3 hStep04 (by framecalc using s2)
    · subst h02; fbranch hbad2 _hok2; · exact absurd rfl hbad2
      wp_unfold
      have s1 := sep_mono (P' := CaFullSlot ipi) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm2 : (CaFullAt st1 ipi iE ⋆ _) m2)
      have s2 := sep_mono (P' := CaUnaryPre L st2 cs2 resPtr xPtr x R)
        (fun _ h => caTrans_unaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1 h)
        (by framecalc using s1 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m2)
      exact hJ1 st2 ar3 cs2 m2 hStep03 (by framecalc using s2)
  · subst h01; fbranch hbad1 _hok1; · exact absurd rfl hbad1
    wp_unfold
    have s1 := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm1 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m1)
    exact hJ1 st1 ar2 cs1 m1 hStep02 (by framecalc using s1)

set_option maxHeartbeats 400000 in
private theorem caExpSingle_try_log (Γ : Env) (hT : CaTransLaws)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hPowSi : Γ.Has "ca_pow_si" caPowSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr ipi piC ratio : BitVec 64}
    {st stK : PoolState} {ar arK : ArenaState} {cs csK : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {k : Nat} {ek : CaExtEntry}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mK : Mem 64}
    {Jnext : Cont []}
    (hStepK : CaStep st stK ar arK cs csK) (hcsWf : cs.Wf L) (hcsKWf : csK.Wf L)
    (hwfX : CaElemWf cs x)
    (hDenX : caDen cs.toRef x = some zx)
    (hkLt : k < csK.exts.length) (hGetEK : csK.exts[k]? = some ek)
    (hKind : ek.kind = .constLog2 ∨
      ∃ arg aidx argE, ek.kind = .logOf arg ∧ ek.argIdx = some aidx ∧
        csK.args[aidx]? = some argE ∧ CaElemWf csK argE ∧
        caFieldScale csK (caElemFieldIdx argE) = 1 ∧ caDen csK.toRef argE = some arg)
    (hmK : (CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
            CaUnaryPre L stK csK resPtr xPtr x R) mK)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (cs.LogNonzero → caDen cs'.toRef xr = some (caComplexExp zx)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m')
    (hJnext : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
       CaUnaryPre L st' cs' resPtr xPtr x R) m' → Jnext () m') :
    let ekPtr := L.extsPtr + BitVec.ofNat 64 (224 * k)
    wp Γ Q X
      (.group (sig := [[]]) (fun _Jl => Blocks.cons (fun _ => .jump Jnext ()) Blocks.nil)
        fun Jl =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_ext_gen"
          (Arg.var ctx, Arg.var piC, Arg.var (BitVec.ofNat 64 k), ()) fun r1 =>
        .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
        .jnz (Arg.var b1.1)
          (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
             (Arg.var ctx, Arg.var ratio, Arg.var xPtr, Arg.var piC, ()) fun r2 =>
           .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
           .jnz (Arg.var b2.1)
             (.let_ { code := .add i64, args := (Arg.var ratio, Arg.imm 8, ()) } fun pSp =>
              .load i64 (Arg.var pSp.1) fun ldSp =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldSp, Arg.imm 0, ()) } fun bSp =>
              .jnz (Arg.var bSp.1)
                (.load i64 (Arg.var ratio) fun ldFi =>
                 .let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldFi, Arg.imm 0, ()) }
                     fun bFi =>
                 .jnz (Arg.var bFi.1)
                   (.let_ { code := .add i64, args := (Arg.var ratio, Arg.imm 24, ()) } fun pD =>
                    .load i64 (Arg.var pD.1) fun ldD =>
                    .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
                      (Arg.var L.poolPtr, Arg.var ldD, Arg.imm 3, ()) fun rCmp =>
                    .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun z0 =>
                    .let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var rCmp.1, Arg.var z0.1, ()) }
                        fun bCmp =>
                    .jnz (Arg.var bCmp.1)
                      (.let_
                        { code := .add i64, args := (Arg.var ratio, Arg.imm 16, ()) } fun pN1 =>
                       .load i64 (Arg.var pN1.1) fun ldN1 =>
                       .let_ { code := .and i64, args := (Arg.var ldN1, Arg.imm 1, ()) } fun aN =>
                       .let_
                         { code := .cmp .ne i64 .bool rfl, args := (Arg.var aN.1, Arg.imm 0, ()) }
                           fun bN =>
                       .jnz (Arg.var bN.1)
                         (.let_
                           { code := .add i64, args := (Arg.var ratio, Arg.imm 16, ()) } fun pN2 =>
                          .load i64 (Arg.var pN2.1) fun ldN2 =>
                          .let_
                            { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun s1 =>
                          .let_
                            { code := .ashr i64, args := (Arg.var ldN2, Arg.var s1.1, ()) }
                              fun mW =>
                          .let_
                            { code := .neg i32, args := (Arg.imm (64 : BitVec 32), ()) } fun n64 =>
                          .let_ { code := .sext 32 64, args := (Arg.var n64.1, ()) } fun n64s =>
                          .let_
                            { code := .cmp .sge i64 .bool rfl, args :=
                              (Arg.var mW.1, Arg.var n64s.1, ()) } fun bm1 =>
                          .jnz (Arg.var bm1.1)
                            (.let_
                              { code := .sext 32 64, args := (Arg.imm (64 : BitVec 32), ()) }
                                fun p64s =>
                             .let_
                               { code := .cmp .sle i64 .bool rfl, args :=
                                 (Arg.var mW.1, Arg.var p64s.1, ()) } fun bm2 =>
                             .jnz (Arg.var bm2.1)
                               (.load i64 (Arg.var ekPtr) fun ldK =>
                                .let_
                                  { code := .cmp .eq i64 .bool rfl, args :=
                                    (Arg.var ldK, Arg.imm 2, ()) } fun bL2 =>
                                .jnz (Arg.var bL2.1)
                                  (.let_
                                    { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) }
                                      fun two64 =>
                                   .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
                                     (Arg.var ctx, Arg.var piC, Arg.var two64.1, ()) fun rS =>
                                   .let_
                                     { code := .cmp .eq i64 .bool rfl, args :=
                                       (Arg.var rS.1, Arg.imm 0, ()) } fun bS =>
                                   .jnz (Arg.var bS.1) (.ret (Arg.imm 0, ()))
                                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_pow_si"
                                        (Arg.var ctx, Arg.var resPtr, Arg.var piC, Arg.var mW.1, ())
                                          fun rP =>
                                      .ret (Arg.var rP.1, ())))
                                  (.let_
                                    { code := .add i64, args := (Arg.var ctx, Arg.imm 72, ()) }
                                      fun pAr =>
                                   .load i64 (Arg.var pAr.1) fun ldAr =>
                                   .let_
                                     { code := .add i64, args := (Arg.var ekPtr, Arg.imm 16, ()) }
                                       fun pAI =>
                                   .load i64 (Arg.var pAI.1) fun ldAI =>
                                   .let_
                                     { code := .mul i64, args := (Arg.var ldAI, Arg.imm 144, ()) }
                                       fun pOff =>
                                   .let_
                                     { code := .add i64, args :=
                                       (Arg.var ldAr, Arg.var pOff.1, ()) } fun pArg =>
                                   .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_pow_si"
                                     (Arg.var ctx, Arg.var resPtr, Arg.var pArg.1, Arg.var mW.1, ())
                                       fun rP =>
                                   .ret (Arg.var rP.1, ())))
                               (.jump Jl.1 ()))
                            (.jump Jl.1 ()))
                         (.jump Jl.1 ()))
                      (.jump Jl.1 ()))
                   (.jump Jl.1 ()))
                (.jump Jl.1 ()))
             (.jump Jl.1 ()))
          (.jump Jl.1 ())) mK := by
  intro ekPtr
  refine wp_join0 (fun mL => ∃ stL arL csL, CaStep st stL ar arL cs csL ∧
      (CaCtxFullAt L ctx stL arL csL ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
       CaUnaryPre L stL csL resPtr xPtr x R) mL)
    (fun _ mL ⟨stL, arL, csL, hStL, hmL⟩ => by
      simp only [Blocks.get]; wp_unfold; exact hJnext stL arL csL mL hStL hmL)
    (fun Jl hJl => ?_)
  have hkBv : (BitVec.ofNat 64 k).toNat = k := by
    have : csK.exts.length ≤ L.extCap := hcsKWf.2.1
    have : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stK, arK, csK, _, hStepK.1, hStepK.2.2.1, by framecalc using hmK,
    fun rc1 st1 ar1 cs1 genE m1 hrc1 hStep1 hExts1 => ?_⟩
  have hStep01 := CaStep.trans hStepK hStep1
  dsimp only; refine ⟨fun h11 hwfG _ hDenG hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch _hok1 hbad1; rotate_left; · exact absurd hbad1 (by decide)
    have hDenGen : caDen cs1.toRef genE = some ek.kind.denote :=
      hDenG ek (by rw [hExts1, hkBv]; exact hGetEK)
    have hm1U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm1 : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) m1)
    have hDivPre : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆
        CaBinPre L st1 cs1 ratio xPtr piC x genE
          (CaFullAt st1 piC genE ⋆ CaFullSlot ipi ⋆ CaUnaryPre L st1 cs1 resPtr xPtr x R)) m1 :=
      caFullSlot_readable_to_binPre_ctx (by framecalc using hm1U)
        (fun mR hR => by
          obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
            (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) mR)
          exact CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_caReadable hU))
        (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot ipi ⋆
          CaUnaryPre L st1 cs1 resPtr xPtr x R) (by framecalc using hR)))
    have hwfX1 := caElemWf_mono_ctx hStep01.2.2.2.2.1 hwfX
    refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar1, cs1, x, genE, _, hStep01.1, hStep01.2.2.1, hwfX1, hwfG, hDivPre,
      fun rc2 st2 ar2 cs2 rE m2 hrc2 hStep2 => ?_⟩
    have hStep02 := CaStep.trans hStep01 hStep2
    dsimp only; refine ⟨fun h12 hwfR _ _ hDenR hDenRZ _ hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch _hok2 hbad2; rotate_left; · exact absurd hbad2 (by decide)
      have hDrop2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆
          CaFullSlot ratio ⋆ CaUnaryPre L st2 cs2 resPtr xPtr x R) m2 := by
        have s1 := sep_mono (P' := CaFullSlot piC) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hm2 : (CaFullAt st1 piC genE ⋆ _) m2)
        have s2 := sep_mono (P' := CaFullSlot ratio) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using s1 : (CaFullAt st2 ratio rE ⋆ _) m2)
        have s3 := sep_mono (P' := CaUnaryPre L st2 cs2 resPtr xPtr x R)
          (fun _ h => caTrans_unaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1 h)
          (by framecalc using s2 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m2)
        framecalc using s3
      have hRdR : CaReads st2 m2 ratio rE :=
        caFullAt_to_caReads (R := _) (by framecalc using hm2 : (CaFullAt st2 ratio rE ⋆ _) m2)
      have hcs2Wf : cs2.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hm2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ _) m2)).1
      wp_unfold
      cases rE with
      | special tag =>
        refine ⟨BitVec.ofNat 64 tag, hRdR.2.1, ?_⟩
        fbranch h0 _hNz
        · exfalso; have h1 := congrArg BitVec.toNat h0
          have hPos : 0 < tag := hwfR.1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfR.2] at h1
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1; omega
        · exact hJl m2 ⟨st2, ar2, cs2, hStep02, hDrop2⟩
      | nf fi _ =>
        refine ⟨0#64, hRdR.2.1, ?_⟩
        fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
        refine ⟨BitVec.ofNat 64 fi, hRdR.1, ?_⟩
        fbranch hfi0 _hfiNz
        · exfalso; have hfiLt : fi < L.fieldCap := Nat.lt_of_lt_of_le hwfR.1 hcs2Wf.2.2.1
          have : L.fieldCap < 2 ^ 24 := hcs2Wf.1.2.2.2.2.2.2.1
          have h1 := congrArg BitVec.toNat hfi0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
          subst h1; obtain ⟨_, _, hG⟩ := hwfR.2.1; rw [hcs2Wf.2.2.2.2.1] at hG; cases hG
        · exact hJl m2 ⟨st2, ar2, cs2, hStep02, hDrop2⟩
      | mpolyQ fi _ _ =>
        refine ⟨0#64, hRdR.2.1, ?_⟩
        fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
        refine ⟨BitVec.ofNat 64 fi, hRdR.1, ?_⟩
        fbranch hfi0 _hfiNz
        · exfalso; obtain ⟨_, _, _, _, _, hG, _⟩ := hwfR
          have hfiLt : fi < L.fieldCap :=
            Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hG).1 hcs2Wf.2.2.1
          have : L.fieldCap < 2 ^ 24 := hcs2Wf.1.2.2.2.2.2.2.1
          have h1 := congrArg BitVec.toNat hfi0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
          subst h1; rw [hcs2Wf.2.2.2.2.1] at hG; cases hG
        · exact hJl m2 ⟨st2, ar2, cs2, hStep02, hDrop2⟩
      | rat q =>
        refine ⟨0#64, hRdR.2.1, ?_⟩
        fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
        refine ⟨0#64, hRdR.1, ?_⟩
        fbranch _hfi0 hbad2; rotate_left; · exact absurd rfl hbad2
        obtain ⟨mQ, hSubQ, hn, hd, hQCells, hDenN, hDenD⟩ := hRdR.2.2
        have hldN : loadVal m2 i64 (ratio + 16#64) = some hn :=
          loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells))
        have hldD : loadVal m2 i64 (ratio + 24#64) = some hd := by
          have hv := loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells :
            (cell64 (ratio + 16#64 + 8#64) hd ⋆ _) mQ))
          rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at hv
        obtain ⟨Fp2, hSpP2, _, _⟩ :=
          caCtxFullAt_split_pool (by framecalc using hm2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ _) m2)
        have hOneD : BigInt.Denotes st2 3#64 1 :=
          Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
        refine ⟨hd, hldD, ?_⟩
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, (q.den : Int), 1, _, hStep02.1, hDenD, hOneD, by framecalc using hSpP2, ?_⟩
        dsimp only; wp_unfold
        fbranch hDenEq1 _hDenNe1; rotate_left; · exact hJl m2 ⟨st2, ar2, cs2, hStep02, hDrop2⟩
        have hqDen1 : q.den = 1 := by
          have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
          rw [h0] at hDenEq1
          unfold cmpInt64 at hDenEq1; split at hDenEq1
          · exact absurd hDenEq1 (by decide)
          · split at hDenEq1
            · exact absurd hDenEq1 (by decide)
            · omega
        have hqInt : q = (q.num : Rat) := Rat.ext rfl (by rw [hqDen1]; rfl)
        refine ⟨hn, hldN, ?_⟩
        fbranch hnOdd _hnEv; rotate_left; · exact hJl m2 ⟨st2, ar2, cs2, hStep02, hDrop2⟩
        refine ⟨hn, hldN, ?_⟩
        fbranch _hmGe _hmLt; rotate_left; · exact hJl m2 ⟨st2, ar2, cs2, hStep02, hDrop2⟩
        fbranch _hmLe _hmGt; rotate_left; · exact hJl m2 ⟨st2, ar2, cs2, hStep02, hDrop2⟩
        let mW := hn.sshiftRight ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)
        have hmVal : mW.toInt = q.num := bigInt_inline_ashr_one hDenN hnOdd
        -- Extract `ek` in `cs2` to load `ek->kind` and `ek->arg_idx`
        have hCsK2 := CaCtxState.Extends.trans hStep1.2.2.2.2.1 hStep2.2.2.2.2.1
        obtain ⟨ek0, ek2, hG0, hG2, hKind2, hArgIdx2, _, _⟩ := hCsK2.2.2.2.1 k hkLt
        have hek0 : ek0 = ek := Option.some.inj (hG0.symm.trans hGetEK)
        subst ek0
        have hkLt2 : k < cs2.exts.length := (List.getElem?_eq_some_iff.mp hG2).1
        obtain ⟨_, hUnp2⟩ :=
          caCtxFullAt_unpack (by framecalc using hDrop2 : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ _) m2)
        obtain ⟨_, hEK2⟩ := caExtArrayAt_split_sm hkLt2
          (by framecalc using hUnp2 : (CaExtArrayAt st2 L.extsPtr cs2.exts ⋆ _) m2)
        have hEkEq : cs2.exts[k]'hkLt2 = ek2 :=
          Option.some.inj ((List.getElem?_eq_getElem hkLt2).symm.trans hG2)
        rw [hEkEq] at hEK2; unfold CaExtFullAt at hEK2
        obtain ⟨mE, mOE, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hEK2
        have hSubE : memSub mE m2 := by rw [← huE]; exact memSub_union_left hdE
        have hldK : loadVal m2 i64 ekPtr = some (caExtTag ek.kind) := by
          rw [← hKind2]; exact loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
        have hRatioEq :
          (ek.kind.denote ≠ (0, 0) → caComplexDiv zx ek.kind.denote =
            (CReal.ofRat (mW.toInt : Rat), 0)) ∧
            (ek.kind.denote = (0, 0) → zx = (0, 0)) := by
          constructor
          · intro hne
            have hEq := hDenR _ _ (caDen_mono_ctx hcsWf hStep01.2.2.2.2.1 hDenX) hDenGen hne
            have h1 : caComplexDiv zx ek.kind.denote = (CReal.ofRat q, 0) :=
              Option.some.inj hEq.symm
            rw [hmVal, ← hqInt]; exact h1
          · intro h0
            apply Classical.byContradiction; intro hzxNe
            have hNone := hDenRZ
              _ (caDen_mono_ctx hcsWf hStep01.2.2.2.2.1 hDenX) hzxNe (h0 ▸ hDenGen)
            simp [caDen] at hNone
        have hDropRes :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hDrop2 : (CaUnaryPre L st2 cs2 resPtr xPtr x R ⋆ _) m2)
        refine ⟨caExtTag ek.kind, hldK, ?_⟩
        rcases hKind with hL2 | ⟨arg, aidx, argE, hLogEq, hAI, hGetArg, hwfArg, hscArg, hDenArg⟩
        · -- `ek.kind = .constLog2`: `ca_set_si(pi_c, 2)` + `ca_pow_si(res, pi_c, m)`
          have hTag : caExtTag ek.kind = 2#64 := by rw [hL2]; rfl
          rw [hTag]
          fbranch _hEq2 hbad; rotate_left; · exact absurd rfl hbad
          refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st2, ar2, cs2, _, hStep02.1, hStep02.2.2.1, by framecalc using hDropRes,
            fun rcS st3 ar3 m3 hrcS hPS => ?_⟩
          have hStep03 := CaStep.trans hStep02 (CaStep.of_poly hPS)
          dsimp only; refine ⟨fun h1S hm3 => ?_, fun h0S hm3 => ?_⟩
          · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
            have h2i : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
            rw [h2i, show ((2 : Int) : Rat) = 2 from rfl] at hm3
            have hcs3Wf : cs2.Wf L := hcs2Wf
            have hPowPre : (CaCtxFullAt L ctx st3 ar3 cs2 ⋆
                CaUnaryPre L st3 cs2 resPtr piC (.rat 2)
                  (CaFullAt st3 piC (.rat 2) ⋆ CaFullSlot ipi ⋆ CaFullSlot ratio ⋆ R)) m3 :=
              caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm3)
                (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot ipi ⋆
                  CaFullSlot ratio ⋆ R) (by framecalc using hR)))
            refine wp_call_spec hPowSi ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st3, ar3, cs2, .rat 2, _, hStep03.1, hStep03.2.2.1, trivial, hPowPre,
              fun rcP st4 ar4 cs4 xr m4 hrcP hStepP => ?_⟩
            have hStep04 := CaStep.trans hStep03 hStepP
            dsimp only; refine ⟨fun h1P hwfRes hscRes hDenRes hm4 => ?_, fun h0P hm4 => ?_⟩
            · subst h1P; wp_unfold
              refine hSucc st4 ar4 cs4 xr _ m4 hStep04 hwfRes (hscRes (caFieldScale_zero hcs3Wf))
                (fun _ => ?_) (by framecalc using hm4)
              have h2Ne : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h => by
                have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h); grind
              have hEq := hDenRes (CReal.ofRat 2, 0) rfl (fun _ => h2Ne)
              rw [hEq]; congr 1
              have hLog2Eq : caComplexLog (CReal.ofRat 2, 0) = ek.kind.denote := by
                rw [hL2, hT.caComplexLog_real_pos ((cReal_ofRat_lt_iff 0 2).mpr (by decide)),
                  hT.cLog_two]
                rfl
              exact caExp_of_int_mul_log hT h2Ne (hLog2Eq ▸ hRatioEq)
            · subst h0P; wp_unfold; exact hFail st4 ar4 cs4 _ m4 hStep04 (by framecalc using hm4)
          · subst h0S; fbranch _hokS hbadS
            · wp_unfold; exact hFail st3 ar3 cs2 _ m3 hStep03 (by framecalc using hm3)
            · exact absurd rfl hbadS
        · -- `ek.kind = .logOf arg`: `ca_pow_si(res, &ctx->ext_args[aidx], m)`
          have hTag : caExtTag ek.kind = 4#64 := by rw [hLogEq]; rfl
          rw [hTag]
          fbranch hbad _hNe2; · exact absurd hbad (by decide)
          have hldAI : loadVal m2 i64 (ekPtr + 16#64) = some (BitVec.ofNat 64 aidx) := by
            rw [hArgIdx2, hAI] at hECells; dsimp only at hECells
            exact loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
          refine ⟨L.argsPtr, caCtxFullAt_load_args (by framecalc using hDropRes),
            BitVec.ofNat 64 aidx, hldAI, ?_⟩
          rw [show BitVec.ofNat 64 aidx * 144 =
            BitVec.ofNat 64 (144 * aidx) from bv64_mul_144_eq aidx]
          have haidxLt : aidx < csK.args.length := (List.getElem?_eq_some_iff.mp hGetArg).1
          have haidxLt2 : aidx < cs2.args.length := Nat.lt_of_lt_of_le haidxLt hCsK2.2.2.1
          have hGetArg2 : cs2.args[aidx]? = some argE := by
            rw [hCsK2.2.2.2.2.2.1 aidx haidxLt, hGetArg]
          have hPowPre : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
              CaUnaryPre L st2 cs2 resPtr (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) argE
                (CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆ R)) m2 :=
            caFullSlot_readable_to_unaryPre_ctx (by framecalc using hDropRes)
              (fun _ _ => Or.inr (Or.inl ⟨aidx, haidxLt2, rfl, hGetArg2⟩))
          have hwfArg2 := caElemWf_mono_ctx hCsK2 hwfArg
          have hscArg2 : caFieldScale cs2 (caElemFieldIdx argE) = 1 := by
            rw [caFieldScale_elem_mono hcsKWf hCsK2 hwfArg]; exact hscArg
          refine wp_call_spec hPowSi ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st2, ar2, cs2, argE, _, hStep02.1, hStep02.2.2.1, hwfArg2, hPowPre,
            fun rcP st3 ar3 cs3 xr m3 hrcP hStepP => ?_⟩
          have hStep03 := CaStep.trans hStep02 hStepP
          dsimp only; refine ⟨fun h1P hwfRes hscRes hDenRes hm3 => ?_, fun h0P hm3 => ?_⟩
          · subst h1P; wp_unfold
            refine hSucc st3 ar3 cs3 xr _ m3 hStep03 hwfRes (hscRes hscArg2) (fun hLN => ?_)
              (by framecalc using hm3)
            have hArgNe : arg ≠ (0, 0) :=
              hStepK.2.2.2.2.2.2 hLN ek (List.mem_of_getElem? hGetEK) arg hLogEq
            have hEq := hDenRes arg (caDen_mono_ctx hcsKWf hCsK2 hDenArg) (fun _ => hArgNe)
            rw [hEq]; congr 1
            have hDenEq : ek.kind.denote = caComplexLog arg := by rw [hLogEq]; rfl
            exact caExp_of_int_mul_log hT hArgNe (hDenEq ▸ hRatioEq)
          · subst h0P; wp_unfold; exact hFail st3 ar3 cs3 _ m3 hStep03 (by framecalc using hm3)
    · subst h02; fbranch hbad2 _hok2; · exact absurd rfl hbad2
      wp_unfold
      have s1 := sep_mono (P' := CaFullSlot piC) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm2 : (CaFullAt st1 piC genE ⋆ _) m2)
      have s2 := sep_mono (P' := CaUnaryPre L st2 cs2 resPtr xPtr x R)
        (fun _ h => caTrans_unaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1 h)
        (by framecalc using s1 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m2)
      exact hJl m2 ⟨st2, ar2, cs2, hStep02, by framecalc using s2⟩
  · subst h01; fbranch hbad1 _hok1; · exact absurd rfl hbad1
    wp_unfold
    have s1 := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm1 : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) m1)
    exact hJl m1 ⟨st1, ar1, cs1, hStep01, by framecalc using s1⟩

set_option maxHeartbeats 400000 in
private theorem caExpSingle_try_exp (Γ : Env) (hT : CaTransLaws)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hPowSi : Γ.Has "ca_pow_si" caPowSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr ipi piC ratio : BitVec 64}
    {st stK : PoolState} {ar arK : ArenaState} {cs csK : CaCtxState}
    {x argE : CaElemRef} {zx arg : CComplex} {k aidx : Nat} {ek : CaExtEntry}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mK : Mem 64}
    {Jnext : Cont []}
    (hStepK : CaStep st stK ar arK cs csK) (hcsWf : cs.Wf L) (hcsKWf : csK.Wf L)
    (hwfX : CaElemWf cs x)
    (hDenX : caDen cs.toRef x = some zx)
    (hkLt : k < csK.exts.length) (hGetEK : csK.exts[k]? = some ek)
    (hKind : ek.kind = .expOf arg) (hAI : ek.argIdx = some aidx)
    (hGetArg : csK.args[aidx]? = some argE)
    (hwfArg : CaElemWf csK argE) (_hscArg : caFieldScale csK (caElemFieldIdx argE) = 1)
    (hDenArg : caDen csK.toRef argE = some arg)
    (hmK : (CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
            CaUnaryPre L stK csK resPtr xPtr x R) mK)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexExp zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m')
    (hJnext : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
      CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
       CaUnaryPre L st' cs' resPtr xPtr x R) m' → Jnext () m') :
    let ekPtr := L.extsPtr + BitVec.ofNat 64 (224 * k)
    wp Γ Q X
      (.group (sig := [[]]) (fun _Je => Blocks.cons (fun _ => .jump Jnext ()) Blocks.nil)
        fun Je =>
        .let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 72, ()) } fun pAr =>
        .load i64 (Arg.var pAr.1) fun ldAr =>
        .let_ { code := .add i64, args := (Arg.var ekPtr, Arg.imm 16, ()) } fun pAI =>
        .load i64 (Arg.var pAI.1) fun ldAI =>
        .let_ { code := .mul i64, args := (Arg.var ldAI, Arg.imm 144, ()) } fun pOff =>
        .let_ { code := .add i64, args := (Arg.var ldAr, Arg.var pOff.1, ()) } fun pArg =>
        .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
          (Arg.var ctx, Arg.var ratio, Arg.var xPtr, Arg.var pArg.1, ()) fun r1 =>
        .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
        .jnz (Arg.var b1.1)
          (.let_ { code := .add i64, args := (Arg.var ratio, Arg.imm 8, ()) } fun pSp =>
           .load i64 (Arg.var pSp.1) fun ldSp =>
           .let_
             { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldSp, Arg.imm 0, ()) } fun bSp =>
           .jnz (Arg.var bSp.1)
             (.load i64 (Arg.var ratio) fun ldFi =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var ldFi, Arg.imm 0, ()) } fun bFi =>
              .jnz (Arg.var bFi.1)
                (.let_ { code := .add i64, args := (Arg.var ratio, Arg.imm 24, ()) } fun pD =>
                 .load i64 (Arg.var pD.1) fun ldD =>
                 .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
                   (Arg.var L.poolPtr, Arg.var ldD, Arg.imm 3, ()) fun rCmp =>
                 .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun z0 =>
                 .let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var rCmp.1, Arg.var z0.1, ()) }
                     fun bCmp =>
                 .jnz (Arg.var bCmp.1)
                   (.let_ { code := .add i64, args := (Arg.var ratio, Arg.imm 16, ()) } fun pN1 =>
                    .load i64 (Arg.var pN1.1) fun ldN1 =>
                    .let_ { code := .and i64, args := (Arg.var ldN1, Arg.imm 1, ()) } fun aN =>
                    .let_
                      { code := .cmp .ne i64 .bool rfl, args := (Arg.var aN.1, Arg.imm 0, ()) }
                        fun bN =>
                    .jnz (Arg.var bN.1)
                      (.let_
                        { code := .add i64, args := (Arg.var ratio, Arg.imm 16, ()) } fun pN2 =>
                       .load i64 (Arg.var pN2.1) fun ldN2 =>
                       .let_
                         { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun s1 =>
                       .let_
                         { code := .ashr i64, args := (Arg.var ldN2, Arg.var s1.1, ()) } fun mW =>
                       .let_ { code := .neg i32, args := (Arg.imm (64 : BitVec 32), ()) } fun n64 =>
                       .let_ { code := .sext 32 64, args := (Arg.var n64.1, ()) } fun n64s =>
                       .let_
                         { code := .cmp .sge i64 .bool rfl, args :=
                           (Arg.var mW.1, Arg.var n64s.1, ()) } fun bm1 =>
                       .jnz (Arg.var bm1.1)
                         (.let_
                           { code := .sext 32 64, args := (Arg.imm (64 : BitVec 32), ()) }
                             fun p64s =>
                          .let_
                            { code := .cmp .sle i64 .bool rfl, args :=
                              (Arg.var mW.1, Arg.var p64s.1, ()) } fun bm2 =>
                          .jnz (Arg.var bm2.1)
                            (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_ext_gen"
                               (Arg.var ctx, Arg.var piC, Arg.var (BitVec.ofNat 64 k), ()) fun rG =>
                             .let_
                               { code := .cmp .eq i64 .bool rfl, args :=
                                 (Arg.var rG.1, Arg.imm 0, ()) } fun bG =>
                             .jnz (Arg.var bG.1) (.ret (Arg.imm 0, ()))
                               (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_pow_si"
                                  (Arg.var ctx, Arg.var resPtr, Arg.var piC, Arg.var mW.1, ())
                                    fun rP =>
                                .ret (Arg.var rP.1, ())))
                            (.jump Je.1 ()))
                         (.jump Je.1 ()))
                      (.jump Je.1 ()))
                   (.jump Je.1 ()))
                (.jump Je.1 ()))
             (.jump Je.1 ()))
          (.jump Je.1 ())) mK := by
  intro ekPtr
  refine wp_join0 (fun mE => ∃ stE arE csE, CaStep st stE ar arE cs csE ∧
      (CaCtxFullAt L ctx stE arE csE ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
       CaUnaryPre L stE csE resPtr xPtr x R) mE)
    (fun _ mE ⟨stE, arE, csE, hStE, hmE⟩ => by
      simp only [Blocks.get]; wp_unfold; exact hJnext stE arE csE mE hStE hmE)
    (fun Je hJe => ?_)
  wp_unfold
  obtain ⟨_, hUnpK⟩ :=
    caCtxFullAt_unpack (by framecalc using hmK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mK)
  obtain ⟨_, hEK⟩ := caExtArrayAt_split_sm hkLt
    (by framecalc using hUnpK : (CaExtArrayAt stK L.extsPtr csK.exts ⋆ _) mK)
  have hEkEq : csK.exts[k]'hkLt = ek :=
    Option.some.inj ((List.getElem?_eq_getElem hkLt).symm.trans hGetEK)
  rw [hEkEq] at hEK; unfold CaExtFullAt at hEK
  obtain ⟨mE, mOE, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hEK
  rw [hAI] at hECells; dsimp only at hECells
  have hldAI : loadVal mK i64 (ekPtr + 16#64) = some (BitVec.ofNat 64 aidx) :=
    loadVal_of_memSub (by rw [← huE]; exact memSub_union_left hdE)
      (loadVal_cell64 (by framecalc using hECells))
  refine
    ⟨L.argsPtr, caCtxFullAt_load_args (by framecalc using hmK), BitVec.ofNat 64 aidx, hldAI, ?_⟩
  rw [show BitVec.ofNat 64 aidx * 144 = BitVec.ofNat 64 (144 * aidx) from bv64_mul_144_eq aidx]
  have haidxLt : aidx < csK.args.length := (List.getElem?_eq_some_iff.mp hGetArg).1
  have hDivPre : (CaCtxFullAt L ctx stK arK csK ⋆
      CaBinPre L stK csK ratio xPtr (L.argsPtr + BitVec.ofNat 64 (144 * aidx)) x argE
        (CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaUnaryPre L stK csK resPtr xPtr x R)) mK :=
    caFullSlot_readable_to_binPre_ctx (by framecalc using hmK)
      (fun mR hR => by
        obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
          (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mR)
        exact CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_caReadable hU))
      (fun _ _ => Or.inr (Or.inl ⟨aidx, haidxLt, rfl, hGetArg⟩))
  have hwfXK := caElemWf_mono_ctx hStepK.2.2.2.2.1 hwfX
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stK, arK, csK, x, argE, _, hStepK.1, hStepK.2.2.1, hwfXK, hwfArg, hDivPre,
    fun rc1 st1 ar1 cs1 rE m1 hrc1 hStep1 => ?_⟩
  have hStep01 := CaStep.trans hStepK hStep1
  dsimp only; refine ⟨fun h11 hwfR _ _ hDenR hDenRZ _ hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch _hok1 hbad1; rotate_left; · exact absurd hbad1 (by decide)
    have hDrop1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆
        CaFullSlot ratio ⋆ CaUnaryPre L st1 cs1 resPtr xPtr x R) m1 := by
      have s1 := sep_mono (P' := CaFullSlot ratio) (fun _ h => caFullAt_to_caFullSlot h)
        (by framecalc using hm1 : (CaFullAt st1 ratio rE ⋆ _) m1)
      have s2 := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
        (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
        (by framecalc using s1 : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) m1)
      framecalc using s2
    have hRdR : CaReads st1 m1 ratio rE :=
      caFullAt_to_caReads (R := _) (by framecalc using hm1 : (CaFullAt st1 ratio rE ⋆ _) m1)
    have hcs1Wf : cs1.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)).1
    wp_unfold
    cases rE with
    | special tag =>
      refine ⟨BitVec.ofNat 64 tag, hRdR.2.1, ?_⟩
      fbranch h0 _hNz
      · exfalso; have h1 := congrArg BitVec.toNat h0
        have hPos : 0 < tag := hwfR.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfR.2] at h1
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1; omega
      · exact hJe m1 ⟨st1, ar1, cs1, hStep01, hDrop1⟩
    | nf fi _ =>
      refine ⟨0#64, hRdR.2.1, ?_⟩
      fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
      refine ⟨BitVec.ofNat 64 fi, hRdR.1, ?_⟩
      fbranch hfi0 _hfiNz
      · exfalso; have hfiLt : fi < L.fieldCap := Nat.lt_of_lt_of_le hwfR.1 hcs1Wf.2.2.1
        have : L.fieldCap < 2 ^ 24 := hcs1Wf.1.2.2.2.2.2.2.1
        have h1 := congrArg BitVec.toNat hfi0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
        subst h1; obtain ⟨_, _, hG⟩ := hwfR.2.1; rw [hcs1Wf.2.2.2.2.1] at hG; cases hG
      · exact hJe m1 ⟨st1, ar1, cs1, hStep01, hDrop1⟩
    | mpolyQ fi _ _ =>
      refine ⟨0#64, hRdR.2.1, ?_⟩
      fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
      refine ⟨BitVec.ofNat 64 fi, hRdR.1, ?_⟩
      fbranch hfi0 _hfiNz
      · exfalso; obtain ⟨_, _, _, _, _, hG, _⟩ := hwfR
        have hfiLt : fi < L.fieldCap :=
          Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hG).1 hcs1Wf.2.2.1
        have : L.fieldCap < 2 ^ 24 := hcs1Wf.1.2.2.2.2.2.2.1
        have h1 := congrArg BitVec.toNat hfi0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
        subst h1; rw [hcs1Wf.2.2.2.2.1] at hG; cases hG
      · exact hJe m1 ⟨st1, ar1, cs1, hStep01, hDrop1⟩
    | rat q =>
      refine ⟨0#64, hRdR.2.1, ?_⟩
      fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
      refine ⟨0#64, hRdR.1, ?_⟩
      fbranch _hfi0 hbad2; rotate_left; · exact absurd rfl hbad2
      obtain ⟨mQ, hSubQ, hn, hd, hQCells, hDenN, hDenD⟩ := hRdR.2.2
      have hldN : loadVal m1 i64 (ratio + 16#64) = some hn :=
        loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells))
      have hldD : loadVal m1 i64 (ratio + 24#64) = some hd := by
        have hv := loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells :
          (cell64 (ratio + 16#64 + 8#64) hd ⋆ _) mQ))
        rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at hv
      obtain ⟨Fp1, hSpP1, _, _⟩ :=
        caCtxFullAt_split_pool (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ _) m1)
      have hOneD : BigInt.Denotes st1 3#64 1 :=
        Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
      refine ⟨hd, hldD, ?_⟩
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, (q.den : Int), 1, _, hStep01.1, hDenD, hOneD, by framecalc using hSpP1, ?_⟩
      dsimp only; wp_unfold
      fbranch hDenEq1 _hDenNe1; rotate_left; · exact hJe m1 ⟨st1, ar1, cs1, hStep01, hDrop1⟩
      have hqDen1 : q.den = 1 := by
        have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
        rw [h0] at hDenEq1
        unfold cmpInt64 at hDenEq1; split at hDenEq1
        · exact absurd hDenEq1 (by decide)
        · split at hDenEq1
          · exact absurd hDenEq1 (by decide)
          · omega
      have hqInt : q = (q.num : Rat) := Rat.ext rfl (by rw [hqDen1]; rfl)
      refine ⟨hn, hldN, ?_⟩
      fbranch hnOdd _hnEv; rotate_left; · exact hJe m1 ⟨st1, ar1, cs1, hStep01, hDrop1⟩
      refine ⟨hn, hldN, ?_⟩
      fbranch _hmGe _hmLt; rotate_left; · exact hJe m1 ⟨st1, ar1, cs1, hStep01, hDrop1⟩
      fbranch _hmLe _hmGt; rotate_left; · exact hJe m1 ⟨st1, ar1, cs1, hStep01, hDrop1⟩
      let mW := hn.sshiftRight ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64)
      have hmVal : mW.toInt = q.num := bigInt_inline_ashr_one hDenN hnOdd
      have hDropRes :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hDrop1 : (CaUnaryPre L st1 cs1 resPtr xPtr x R ⋆ _) m1)
      have hkBv : (BitVec.ofNat 64 k).toNat = k := by
        have : csK.exts.length ≤ L.extCap := hcsKWf.2.1
        have : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st1, ar1, cs1, _, hStep01.1, hStep01.2.2.1, by framecalc using hDropRes,
        fun rcG st2 ar2 cs2 genE m2 hrcG hStepG hExtsG => ?_⟩
      have hStep02 := CaStep.trans hStep01 hStepG
      dsimp only; refine ⟨fun h1G hwfG hscG hDenG hm2 => ?_, fun h0G hm2 => ?_⟩
      · subst h1G; fbranch hbadG _hokG; · exact absurd hbadG (by decide)
        obtain ⟨ek0, ek1, hG0, hG1, hKind1, _, _, _⟩ := hStep1.2.2.2.2.1.2.2.2.1 k hkLt
        have hek0 : ek0 = ek := Option.some.inj (hG0.symm.trans hGetEK)
        have hDenGen : caDen cs2.toRef genE = some (caComplexExp arg) := by
          rw [hDenG ek1 (by rw [hExtsG, hkBv]; exact hG1), hKind1, hek0, hKind]; rfl
        have hPowPre : (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
            CaUnaryPre L st2 cs2 resPtr piC genE
              (CaFullAt st2 piC genE ⋆ CaFullSlot ipi ⋆ CaFullSlot ratio ⋆ R)) m2 :=
          caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm2)
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot ipi ⋆
              CaFullSlot ratio ⋆ R) (by framecalc using hR)))
        refine wp_call_spec hPowSi ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st2, ar2, cs2, genE, _, hStep02.1, hStep02.2.2.1, hwfG, hPowPre,
          fun rcP st3 ar3 cs3 xr m3 hrcP hStepP => ?_⟩
        have hStep03 := CaStep.trans hStep02 hStepP
        dsimp only; refine ⟨fun h1P hwfRes hscRes hDenRes hm3 => ?_, fun h0P hm3 => ?_⟩
        · subst h1P; wp_unfold
          refine hSucc st3 ar3 cs3 xr _ m3 hStep03 hwfRes (hscRes hscG) ?_ (by framecalc using hm3)
          have hEq := hDenRes (caComplexExp arg) hDenGen (fun _ => hT.caComplexExp_ne_zero arg)
          rw [hEq]; congr 1
          refine caExp_of_int_mul_arg hT ⟨fun hne => ?_, fun h0 => ?_⟩
          · have hD := hDenR _ _ (caDen_mono_ctx hcsWf hStepK.2.2.2.2.1 hDenX) hDenArg hne
            have h1 : caComplexDiv zx arg = (CReal.ofRat q, 0) := Option.some.inj hD.symm
            rw [hmVal, ← hqInt]; exact h1
          · apply Classical.byContradiction; intro hzxNe
            have hNone := hDenRZ
              _ (caDen_mono_ctx hcsWf hStepK.2.2.2.2.1 hDenX) hzxNe (h0 ▸ hDenArg)
            simp [caDen] at hNone
        · subst h0P; wp_unfold; exact hFail st3 ar3 cs3 _ m3 hStep03 (by framecalc using hm3)
      · subst h0G; fbranch _hokG hbadG
        · wp_unfold; exact hFail st2 ar2 cs2 _ m2 hStep02 (by framecalc using hm2)
        · exact absurd rfl hbadG
  · subst h01; fbranch hbad1 _hok1; · exact absurd rfl hbad1
    wp_unfold
    have s1 := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caTrans_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
      (by framecalc using hm1 : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) m1)
    exact hJe m1 ⟨st1, ar1, cs1, hStep01, by framecalc using s1⟩

private theorem caExpSingle_list_set_take {α : Type _} {xs ys : List α} {v : Nat}
    (hv : v < ys.length) (hvX : v < xs.length) (hpref : xs.take v = ys.take v) :
    (xs.set v (ys[v]'hv)).take (v + 1) = ys.take (v + 1) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hvX), Nat.min_eq_left (Nat.succ_le_of_lt hv)]
  · intro j h1 h2
    simp only [List.getElem_take]
    by_cases hje : j = v
    · subst hje; simp [List.getElem_set_self]
    · have hjlt : j < v := by simp only [List.length_take, List.length_set] at h1; omega
      rw [List.getElem_set_ne (Ne.symm hje)]
      have h3 := congrArg (fun l => l[j]?) hpref
      rw [List.getElem?_take_of_lt hjlt, List.getElem?_take_of_lt hjlt,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h3
      exact Option.some.inj h3

set_option maxHeartbeats 500000 in
private theorem caExpSingle_unscale_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFieldFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr arg : BitVec 64}
    {st stK : PoolState} {ar arK : ArenaState} {cs csK : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {P0 R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {mK : Mem 64} {Jarg : Cont []}
    (hStepK : CaStep st stK ar arK cs csK) (hcsKWf : csK.Wf L)
    (hwfXK : CaElemWf csK x) (hNotSp : ∀ tag, x ≠ .special tag)
    (hDenXK : caDen csK.toRef x = some zx)
    (hmK : (CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot arg ⋆
            CaUnaryPre L stK csK resPtr xPtr x R ⋆ P0) mK)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJarg : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (argE : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' argE → caFieldScale cs' (caElemFieldIdx argE) = 1 →
      caDen cs'.toRef argE = some zx →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' arg argE ⋆ P ⋆
       CaUnaryPre L st' cs' resPtr xPtr x R) m' → Jarg () m') :
    wp Γ Q X
      (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun pF1 =>
       .load i64 (Arg.var pF1.1) fun ldF1 =>
       .load i64 (Arg.var xPtr) fun ldFi1 =>
       .let_ { code := .mul i64, args := (Arg.var ldFi1, Arg.imm 96, ()) } fun pOff1 =>
       .let_ { code := .add i64, args := (Arg.var ldF1, Arg.var pOff1.1, ()) } fun pFld1 =>
       .let_ { code := .add i64, args := (Arg.var pFld1.1, Arg.imm 80, ()) } fun pV =>
       .load i64 (Arg.var pV.1) fun ldV =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var ldV, Arg.imm 0, ()) } fun bV =>
       .jnz (Arg.var bV.1)
         (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 48, ()) } fun pF2 =>
          .load i64 (Arg.var pF2.1) fun ldF2 =>
          .load i64 (Arg.var xPtr) fun ldFi2 =>
          .let_ { code := .mul i64, args := (Arg.var ldFi2, Arg.imm 96, ()) } fun pOff2 =>
          .let_ { code := .add i64, args := (Arg.var ldF2, Arg.var pOff2.1, ()) } fun pFld2 =>
          .let_ { code := .add i64, args := (Arg.var pFld2.1, Arg.imm 8, ()) } fun pLen =>
          .load i64 (Arg.var pLen.1) fun ldLen =>
          .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
            (Arg.var L.arenaPtr, Arg.imm 8, ()) fun rUf =>
          .let_ { code := .mul i64, args := (Arg.var ldLen, Arg.imm 8, ()) } fun pBytes =>
          .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
            (Arg.var L.arenaPtr, Arg.var pBytes.1, ()) fun rEb =>
          .let_ { code := .cmp .eq i64 .bool rfl,
                  args := (Arg.var rUf.1, Arg.imm 0, ()) } fun bUf =>
          .jnz (Arg.var bUf.1) (.ret (Arg.imm 0, ()))
            (.let_ { code := .cmp .eq i64 .bool rfl,
                     args := (Arg.var rEb.1, Arg.imm 0, ()) } fun bEb =>
             .jnz (Arg.var bEb.1) (.ret (Arg.imm 0, ()))
               (.group (sig := [[i64]]) (fun Js =>
                  Blocks.cons (fun pUi =>
                    .let_ { code := .cmp .ult i64 .bool rfl,
                            args := (Arg.var pUi.1, Arg.var ldLen, ()) } fun bUi =>
                    .jnz (Arg.var bUi.1)
                      (.let_ { code := .mul i64,
                               args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8a =>
                       .let_ { code := .add i64,
                               args := (Arg.var rEb.1, Arg.var pU8a.1, ()) } fun pDst =>
                       .let_ { code := .add i64,
                               args := (Arg.var pFld2.1, Arg.imm 16, ()) } fun pEx =>
                       .load i64 (Arg.var pEx.1) fun ldEx =>
                       .let_ { code := .mul i64,
                               args := (Arg.var pUi.1, Arg.imm 8, ()) } fun pU8b =>
                       .let_ { code := .add i64,
                               args := (Arg.var ldEx, Arg.var pU8b.1, ()) } fun pSrc =>
                       .load i64 (Arg.var pSrc.1) fun ldVal =>
                       .store (t := i64) (Arg.var ldVal) (Arg.var pDst.1)
                         (.let_ { code := .add i64, args := (Arg.var pUi.1, Arg.imm 1, ()) }
                            fun pUn =>
                          .jump Js.1 (Arg.var pUn.1, ())))
                      (.call (as := [i64, i64, i64, i64]) (bs := [i64])
                         "ca_ctx_field_mpoly_from_exts"
                         (Arg.var ctx, Arg.var rUf.1, Arg.var rEb.1, Arg.var ldLen, ()) fun rF =>
                       .let_ { code := .cmp .eq i64 .bool rfl,
                               args := (Arg.var rF.1, Arg.imm 0, ()) } fun bF =>
                       .jnz (Arg.var bF.1) (.ret (Arg.imm 0, ()))
                         (.load i64 (Arg.var rUf.1) fun ldUf =>
                          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_lift_to_field"
                            (Arg.var ctx, Arg.var arg, Arg.var xPtr, Arg.var ldUf, ()) fun rL =>
                          .let_ { code := .cmp .eq i64 .bool rfl,
                                  args := (Arg.var rL.1, Arg.imm 0, ()) } fun bL =>
                          .jnz (Arg.var bL.1) (.ret (Arg.imm 0, ()))
                            (.jump Jarg ()))))
                  Blocks.nil) (fun Js => .jump Js.1 (Arg.imm 0, ())))))
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
            (Arg.var ctx, Arg.var arg, Arg.var xPtr, ()) fun rCp =>
          .let_ { code := .cmp .eq i64 .bool rfl,
                  args := (Arg.var rCp.1, Arg.imm 0, ()) } fun bCp =>
          .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ()))
            (.jump Jarg ()))) mK := by
  wp_unfold
  have hRdX : CaReads stK mK xPtr x :=
    caUnaryPre_to_caReads_full (by framecalc using hmK :
      (CaCtxFullAt L ctx stK arK csK ⋆ CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mK)
  have hldFi : loadVal mK i64 xPtr = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
    cases x with
    | rat _ => exact hRdX.1
    | nf _ _ => exact hRdX.1
    | mpolyQ _ _ _ => exact hRdX.1
    | special tag => exact absurd rfl (hNotSp tag)
  have hDoElse : caFieldScale csK (caElemFieldIdx x) = 1 →
      wp Γ Q X
        (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
           (Arg.var ctx, Arg.var arg, Arg.var xPtr, ()) fun rCp =>
         .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rCp.1, Arg.imm 0, ()) } fun bCp =>
         .jnz (Arg.var bCp.1) (.ret (Arg.imm 0, ()))
           (.jump Jarg ())) mK := fun hscX => by
    have hCpPre : (CaCtxFullAt L ctx stK arK csK ⋆
        CaUnaryPre L stK csK arg xPtr x
          (CaUnaryPre L stK csK resPtr xPtr x R ⋆ P0)) mK :=
      caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmK)
        (fun mR hR => by
          obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
            (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mR)
          exact CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_caReadable hU))
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨L, stK, arK, csK, x, _, hStepK.1, hStepK.2.2.1, hwfXK, hCpPre,
      fun rcC arC mC hrcC harC hEC => ?_⟩
    have hStepC := CaStep.trans hStepK (CaStep.of_arena hStepK.1 harC hEC)
    dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
    · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
      wp_unfold
      exact hJarg stK arC csK x P0 mC hStepC hwfXK hscX hDenXK (by framecalc using hmC)
    · subst h0C; fbranch _hokC hbadC
      · wp_unfold
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
          (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hmC : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mC)
        exact hFail stK arC csK _ mC hStepC (by framecalc using s1)
      · exact absurd rfl hbadC
  obtain ⟨_, hUnpK⟩ :=
    caCtxFullAt_unpack (by framecalc using hmK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mK)
  refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hmK),
    BitVec.ofNat 64 (caElemFieldIdx x), hldFi, ?_⟩
  rw [bv64_mul_96_sm]
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    dsimp only [caElemFieldIdx]
    have h0Lt : 0 < csK.fields.length := (List.getElem?_eq_some_iff.mp hcsKWf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caFieldArrayAt_split_sm h0Lt
      (by framecalc using hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hEq0 : csK.fields[0]'h0Lt = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hcsKWf.2.2.2.2.1)
    rw [hEq0] at hF0; dsimp only [CaFieldFullAt] at hF0
    refine ⟨0#64, loadVal_cell64 (by framecalc using hF0), ?_⟩
    fbranch hbad _hok; · exact absurd rfl hbad
    exact hDoElse (caFieldScale_zero hcsKWf)
  | nf fi poly =>
    obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfXK
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_sm hfiLt
      (by framecalc using hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hFEq : csK.fields[fi]'hfiLt = .nf extIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF
    have hldV : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) = some 0#64 :=
      loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
        (loadVal_cell64 (by framecalc using hFCells))
    refine ⟨0#64, hldV, ?_⟩
    fbranch hbad _hok; · exact absurd rfl hbad
    exact hDoElse (by simp [caFieldScale, caElemFieldIdx, hGetF, CaFieldEntry.scale])
  | mpolyQ fi Nx Dx =>
    obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfXK
    have hfiLt : fi < csK.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hFWf := hcsKWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_sm hfiLt
      (by framecalc using hUnpK : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mK)
    have hFEq : csK.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨extPtr, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF
    have hSubF : memSub mF mK := by rw [← huF]; exact memSub_union_left hdF
    have hldV : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) =
        some (if isVieta then 1#64 else 0#64) :=
      loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
    refine ⟨if isVieta then 1#64 else 0#64, hldV, ?_⟩
    cases isVieta with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      fbranch hbad _hok; · exact absurd rfl hbad
      have hsc1 : sc = 1 := hFWf.2.2.2.2.1 rfl
      exact hDoElse (by simp [caFieldScale, caElemFieldIdx, hGetF, CaFieldEntry.scale, hsc1])
    | true =>
      simp only [↓reduceIte]
      fbranch _hokV hbadV; rotate_left; · exact absurd hbadV (by decide)
      have hesPos : 0 < es.length := hFWf.2.2.2.2.2.2.1
      have hesLt : es.length < 2 ^ 24 := hFWf.2.2.1
      have hldLen : loadVal mK i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
          some (BitVec.ofNat 64 es.length) :=
        loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
      refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hmK),
        BitVec.ofNat 64 fi, hldFi, ?_⟩
      rw [bv64_mul_96_sm]
      refine ⟨BitVec.ofNat 64 es.length, hldLen, ?_⟩
      refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStepK.2.2.1 rfl 8#64 rfl (by decide)
        (by framecalc using hmK) (fun ufslot ar1 m1 har1 hE1 hm1 => ?_)
      have hBytesEq : (BitVec.ofNat 64 es.length * 8#64).toNat = 8 * es.length := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hAlEq : ((if (BitVec.ofNat 64 es.length * 8#64).toNat = 0 then 8
          else (BitVec.ofNat 64 es.length * 8#64).toNat) + 7) / 8 * 8 = 8 * es.length := by
        rw [hBytesEq]; simp only [show ¬ (8 * es.length = 0) by omega, ↓reduceIte]; omega
      refine wp_ca_arena_alloc_opt (al := 8 * es.length) hAlloc har1 rfl
        (BitVec.ofNat 64 es.length * 8#64) rfl hAlEq
        (by framecalc using hm1) (fun ebuf ar2 m2 har2 hE2 hm2 => ?_)
      have hStep02 :=
        CaStep.trans hStepK (CaStep.of_arena hStepK.1 har2 (ArenaState.Extends.trans hE1 hE2))
      have hFail2 : Q (0#64, ()) m2 := by
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
          (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm2 : (CaUnaryPre L stK csK resPtr xPtr _ R ⋆ _) m2)
        exact hFail stK ar2 csK _ m2 hStep02 (by framecalc using s1)
      fbranch huf0 hufNz; · exact hFail2
      fbranch heb0 hebNz; · exact hFail2
      simp only [show ufslot ≠ 0#64 from hufNz, show ebuf ≠ 0#64 from hebNz, ↓reduceIte] at hm2
      obtain ⟨wUf, hm2U⟩ : ∃ wUf : BitVec 64,
          (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ region ebuf (8 * es.length) ⋆
           CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0) m2 := by
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm2 :
          (region ufslot 8 ⋆ (CaCtxFullAt L ctx stK ar2 csK ⋆ region ebuf (8 * es.length) ⋆
            CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0)) m2)
        obtain ⟨w, hw⟩ := region8_to_cell64 hA
        exact ⟨w, by have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hw, hB⟩; framecalc using ht⟩
      obtain ⟨ws0, hws0Len, hm2A⟩ : ∃ ws0 : List (BitVec 64), ws0.length = es.length ∧
          (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ array64 ebuf ws0 ⋆
           CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0) m2 := by
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm2U :
          (region ebuf (8 * es.length) ⋆ (CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆
            CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0)) m2)
        obtain ⟨ws, hlen, hws⟩ := region_to_array64C es.length ebuf (by omega) hA
        exact ⟨ws, hlen, by have ht := sep_iff.mpr ⟨mA, mB, hu, hd, hws, hB⟩; framecalc using ht⟩
      let target : List (BitVec 64) := es.map (BitVec.ofNat 64)
      let InvU : Nat × List (BitVec 64) → Prop := fun ⟨ui, cur⟩ =>
        ui ≤ es.length ∧ cur.length = es.length ∧ cur.take ui = target.take ui
      let MemU : Nat × List (BitVec 64) → Mem 64 → Prop := fun ⟨_, cur⟩ =>
        CaCtxFullAt L ctx stK ar2 csK ⋆ cell64 ufslot wUf ⋆ array64 ebuf cur ⋆
        CaFullSlot arg ⋆ CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ P0
      refine wp_while_record (α := Nat × List (BitVec 64))
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => es.length - s.1)
        InvU MemU emp
        (fun Ju hJu => by
          wp_unfold
          exact hJu (0, ws0) m2 ⟨Nat.zero_le _, hws0Len, rfl⟩
            (by dsimp only [MemU]; framecalc using hm2A))
        (fun Ju ⟨ui, cur⟩ mlU ⟨huiLe, hcurLen, hpref⟩ hmlU ihU => ?_)
      simp only [Blocks.get]; wp_unfold; dsimp only [MemU] at hmlU
      have huiNat : (BitVec.ofNat 64 ui).toNat = ui := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlenNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      fbranch huiLt huiGe
      · have huiLt' : ui < es.length := by rw [huiNat, hlenNat] at huiLt; exact huiLt
        obtain ⟨_, hUnpU⟩ :=
          caCtxFullAt_unpack (by framecalc using hmlU : (CaCtxFullAt L ctx stK ar2 csK ⋆ _) mlU)
        obtain ⟨_, hFU⟩ := caFieldArrayAt_split_sm hfiLt
          (by framecalc using hUnpU : (CaFieldArrayAt stK L.fieldsPtr csK.fields ⋆ _) mlU)
        rw [hFEq] at hFU; unfold CaFieldFullAt at hFU
        obtain ⟨mFU, _, huFU, hdFU, ⟨extPtrU, _, _, _, _, _, _, hFCellsU⟩, _⟩ := sep_iff.mp hFU
        have hSubFU : memSub mFU mlU := by rw [← huFU]; exact memSub_union_left hdFU
        have hldExP : loadVal mlU i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
            some extPtrU := loadVal_of_memSub hSubFU (loadVal_cell64 (by framecalc using hFCellsU))
        have hui8 : BitVec.ofNat 64 ui * (8 : BitVec 64) = BitVec.ofNat 64 (8 * ui) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
          rw [Nat.mod_mul_mod, Nat.mul_comm]
        have hldElem : loadVal mlU i64 (extPtrU + BitVec.ofNat 64 ui * 8) =
            some (target[ui]'(by simp [target, huiLt'])) := by
          have hv := loadVal_of_memSub hSubFU (loadVal_array64 (i := ui) (by simp [target, huiLt'])
            (by framecalc using hFCellsU : (array64 extPtrU target ⋆ _) mFU))
          rwa [hui8]
        refine ⟨extPtrU, hldExP, target[ui]'(by simp [target, huiLt']), hldElem, ?_⟩
        rw [hui8]
        obtain ⟨hsU, hmU1⟩ := store_array64 (a := ebuf) (xs := cur) (i := ui)
          (target[ui]'(by simp [target, huiLt'])) (by omega)
          (by framecalc using hmlU : (array64 ebuf cur ⋆ _) mlU)
        refine ⟨hsU, ?_⟩
        generalize storeMem mlU i64 (ebuf + BitVec.ofNat 64 (8 * ui))
          (target[ui]'(by simp [target, huiLt'])) = mU1 at hmU1 ⊢
        rw [bv64_ofNat_add_one (by omega)]
        exact ihU (ui + 1, cur.set ui (target[ui]'(by simp [target, huiLt']))) mU1
          (by dsimp only; omega)
          ⟨by omega, by simp [hcurLen],
           caExpSingle_list_set_take (by simp [target, huiLt']) (by omega) hpref⟩
          (by dsimp only [MemU]; framecalc using hmU1)
      · have huiEq : ui = es.length := by rw [huiNat, hlenNat] at huiGe; omega
        subst huiEq
        have hcurEq : cur = target := by
          have h1 : cur.take es.length = cur := List.take_of_length_le (by omega)
          have h2 : target.take es.length = target := List.take_of_length_le (by simp [target])
          rw [← h1, ← h2]; exact hpref
        subst hcurEq
        have hTargetBnd : ∀ w ∈ target, w.toNat < csK.exts.length := by
          intro w hw
          simp only [target, List.mem_map] at hw
          obtain ⟨ei, heiMem, rfl⟩ := hw
          have heiLt : ei < csK.exts.length := hFWf.2.1 ei heiMem
          have hCap : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
          have hLen : csK.exts.length ≤ L.extCap := hcsKWf.2.1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact heiLt
        refine wp_call_spec hFieldFromExts ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stK, ar2, csK, wUf, target, _, hStep02.1, har2,
          by simp [target, hlenNat], hTargetBnd, by framecalc using hmlU,
          fun rcF st3 ar3 cs3 ufi m3 hrcF hStepF _ => ?_⟩
        have hStep03 := CaStep.trans hStep02 hStepF
        dsimp only; refine ⟨fun h1F ⟨fU, hGetFU, hScaleFU, _⟩ hm3 => ?_, fun h0F _ hCsEq hm3 => ?_⟩
        · subst h1F; fbranch hbadF _hokF; · exact absurd hbadF (by decide)
          wp_unfold
          refine ⟨BitVec.ofNat 64 ufi, loadVal_cell64 (by framecalc using hm3), ?_⟩
          have hcs3Wf : cs3.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ _) m3)).1
          have hufiLt : ufi < cs3.fields.length := (List.getElem?_eq_some_iff.mp hGetFU).1
          have hufiNat : (BitVec.ofNat 64 ufi).toNat = ufi := by
            have : cs3.fields.length ≤ L.fieldCap := hcs3Wf.2.2.1
            have : L.fieldCap < 2 ^ 24 := hcs3Wf.1.2.2.2.2.2.2.1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hm3U := sep_mono (P' := CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R)
            (fun _ h => caTrans_unaryPre_mono hStepF.2.1 hStepF.2.2.2.2.1 h)
            (by framecalc using hm3 :
              (CaUnaryPre L stK csK resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m3)
          have hLiftPre : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆
              CaUnaryPre L st3 cs3 arg xPtr (.mpolyQ fi Nx Dx)
                (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
                 cell64 ufslot (BitVec.ofNat 64 ufi) ⋆ array64 ebuf target ⋆ P0)) m3 :=
            caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm3U)
              (fun mR hR => by
                obtain ⟨mU, _, rfl, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hR :
                  (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mR)
                exact CaReadable.mono_mem (memSub_union_left hdU) (caUnaryPre_to_caReadable hU))
          have hwfX3 := caElemWf_mono_ctx (x := .mpolyQ fi Nx Dx) hStepF.2.2.2.2.1
            ⟨es, ideal, true, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩
          refine wp_call_spec hLift ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st3, ar3, cs3, .mpolyQ fi Nx Dx, fU, _, hStep03.1, hStep03.2.2.1, hwfX3,
            by rw [hufiNat]; exact hGetFU, hLiftPre,
            fun rcL st4 ar4 argE m4 hrcL hPL => ?_⟩
          have hStep04 := CaStep.trans hStep03 (CaStep.of_poly hPL)
          dsimp only; refine ⟨fun h1L hwfArg _ _ hDenL _ hm4 => ?_, fun h0L hm4 => ?_⟩
          · subst h1L; fbranch hbadL _hokL; · exact absurd hbadL (by decide)
            wp_unfold
            have hm4U := sep_mono (P' := CaUnaryPre L st4 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R)
              (fun _ h => caTrans_unaryPre_mono hPL.2.1 (CaCtxState.Extends.refl cs3) h)
              (by framecalc using hm4 :
                (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m4)
            have ⟨hDenArg, hFiArg⟩ := hDenL zx (caDen_mono_ctx hcsKWf hStepF.2.2.2.2.1 hDenXK)
            have hScArg : caFieldScale cs3 (caElemFieldIdx argE) = 1 := by
              rw [hFiArg, hufiNat]; simp [caFieldScale, hGetFU, hScaleFU]
            exact hJarg st4 ar4 cs3 argE
              (cell64 ufslot (BitVec.ofNat 64 ufi) ⋆ array64 ebuf target ⋆ P0) m4
              hStep04 hwfArg hScArg hDenArg (by framecalc using hm4U)
          · subst h0L; fbranch _hokL hbadL
            · wp_unfold
              have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                (fun _ h => caTrans_unaryPre_to_caFullSlot h)
                (by framecalc using hm4 :
                  (CaUnaryPre L st3 cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m4)
              exact hFail st4 ar4 cs3 _ m4 hStep04 (by framecalc using s1)
            · exact absurd rfl hbadL
        · subst h0F; subst hCsEq; fbranch _hokF hbadF
          · wp_unfold
            have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caTrans_unaryPre_to_caFullSlot h)
              (by framecalc using hm3 :
                (CaUnaryPre L stK cs3 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) m3)
            exact hFail st3 ar3 cs3 _ m3 hStep03 (by framecalc using s1)
          · exact absurd rfl hbadF

/-! ## 3. Main Theorem: `ca_exp_single_wp` (Fn 45) -/

set_option maxHeartbeats 600000 in
theorem ca_exp_single_wp (Γ : Env) (hT : CaTransLaws)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hRoot : Γ.Has "ca_root_of_unity" caRootOfUnityFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hPowSi : Γ.Has "ca_pow_si" caPowSiFullSpec)
    (hFieldFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hLift : Γ.Has "ca_lift_to_field" caLiftToFieldFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hFindUnary : Γ.Has "ca_ctx_ext_find_or_add_unary" caCtxExtFindOrAddUnaryFullSpec) :
    ∀ xs m Q X, caExpSingleFullSpec xs m Q X → Func.wp Γ ca_exp_single.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_exp_single, ca_exp_single_body]
  wp_unfold
  have hRdX0 : CaReads st m xPtr x :=
    caUnaryPre_to_caReads_full (P := emp) (by framecalc using hm)
  -- Branch 1: `if (x->special != CA_SPECIAL_NONE)`
  have hldSpX : ∃ sp : BitVec 64, loadVal m i64 (xPtr + 8#64) = some sp ∧
      (sp = 0#64 ↔ ∀ tag, x ≠ .special tag) := by
    cases x with
    | rat _ => exact ⟨0#64, hRdX0.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
    | nf _ _ => exact ⟨0#64, hRdX0.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
    | mpolyQ _ _ _ => exact ⟨0#64, hRdX0.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
    | special tag =>
      have hNz : BitVec.ofNat 64 tag ≠ 0#64 := fun h => by
        have h1 := congrArg BitVec.toNat h
        have hPos : 0 < tag := hwfX.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfX.2] at h1
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; omega
      exact ⟨BitVec.ofNat 64 tag, hRdX0.2.1, ⟨fun h => absurd h hNz, fun h => absurd rfl (h tag)⟩⟩
  obtain ⟨spX, hldSp, hSpIff⟩ := hldSpX
  refine ⟨spX, hldSp, ?_⟩
  fbranch hSpNz hSp0
  · have hmSl :=
      sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
      (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m)
    obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ := sep_iff.mp
      (by framecalc using hmSl : (CaFullSlot resPtr ⋆ _) m)
    have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
    refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hst, by framecalc using hmHdr, fun m1 hm1 => ?_⟩
    dsimp only; wp_unfold
    have hm1Rat := sep_mono (P' := CaFullAt st resPtr (.rat 0)) (fun _ h => caInitAt_to_rat0 h)
      (by framecalc using hm1 : (CaInitAt st resPtr ⋆ _) m1)
    dsimp only [CaFullAt] at hm1Rat
    obtain ⟨hst1, hm2⟩ :=
      store_cell64 (m := m1) 1#64 (by framecalc using hm1Rat : (cell64 (resPtr + 8#64) 0#64 ⋆ _) m1)
    refine ⟨hst1, ?_⟩
    generalize storeMem m1 i64 (resPtr + 8#64) 1#64 = ms1 at hm2 ⊢
    have hAtSp :
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st resPtr (.special 1) ⋆ MemDom DR0 ⋆ R) ms1 := by
      obtain ⟨mR, mOR, huR, hdR, hR, hOR⟩ := sep_iff.mp (by framecalc using hm2 :
        ((cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 1#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
          region (resPtr + 32#64) 112) ⋆ (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) ms1)
      have hSp1 : CaFullAt st resPtr (.special 1) mR := caInitAt_to_special hR
      have ht :
        (CaFullAt st resPtr (.special 1) ⋆ (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) ms1 :=
        sep_iff.mpr ⟨mR, mOR, huR, hdR, hSp1, hOR⟩
      framecalc using ht
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := ms1) (P := MemDom DR0) har (by framecalc using hAtSp)
    have hIsSp : ∃ tag, x = .special tag := by
      cases x with
      | special tag => exact ⟨tag, rfl⟩
      | rat _ | nf _ _ | mpolyQ _ _ _ =>
        exact absurd (hSpIff.mpr (fun _ h => by cases h)) hSpNz
    exact (hQ 1#64 st arF cs (.special 1) ms1 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1 rfl
      ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf)
      (fun _ hz _ => by obtain ⟨tag, rfl⟩ := hIsSp; simp [caDen] at hz)
      (fun _ => ⟨1, rfl⟩) (by framecalc using hmF)
  -- Now `x` is NOT `.special`, so `caDen cs.toRef x = some zx`!
  have hNotSp : ∀ tag, x ≠ .special tag := hSpIff.mp hSp0
  have hExZx : ∃ zx, caDen cs.toRef x = some zx :=
    hDefOrSp.elim id (fun ⟨tag, hEq⟩ => absurd hEq (hNotSp tag))
  obtain ⟨zx, hDenX⟩ := hExZx
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (cs.LogNonzero → caDen cs'.toRef xr = some (caComplexExp zx)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfR (fun _ => hscR)
        (fun z hz hLN => by rw [Option.some.inj (hz.symm.trans hDenX)]; exact hDenR hLN)
        (fun ⟨tag, hx⟩ => absurd hx (hNotSp tag)) (by framecalc using hmF)
  -- Join `J0`: after `if (x->field_idx == 0 && x->q.num == BI_ZERO)`
  refine wp_join0 (fun m0 => m = m0) (fun _ m0 hm0 => ?_) (fun J0 hJ0 => ?_)
  rotate_left
  · wp_unfold
    cases x with
    | special tag => exact absurd rfl (hNotSp tag)
    | nf fi _ =>
      refine ⟨BitVec.ofNat 64 fi, hRdX0.1, ?_⟩
      fbranch hfi0 _hfiNz
      · exfalso; have hfiLt : fi < L.fieldCap := Nat.lt_of_lt_of_le hwfX.1 hcsWf.2.2.1
        have : L.fieldCap < 2 ^ 24 := hcsWf.1.2.2.2.2.2.2.1
        have h1 := congrArg BitVec.toNat hfi0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
        subst h1; obtain ⟨_, _, hG⟩ := hwfX.2.1; rw [hcsWf.2.2.2.2.1] at hG; cases hG
      · exact hJ0 m rfl
    | mpolyQ fi _ _ =>
      refine ⟨BitVec.ofNat 64 fi, hRdX0.1, ?_⟩
      fbranch hfi0 _hfiNz
      · exfalso; obtain ⟨_, _, _, _, _, hG, _⟩ := hwfX
        have hfiLt : fi < L.fieldCap :=
          Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hG).1 hcsWf.2.2.1
        have : L.fieldCap < 2 ^ 24 := hcsWf.1.2.2.2.2.2.2.1
        have h1 := congrArg BitVec.toNat hfi0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at h1
        subst h1; rw [hcsWf.2.2.2.2.1] at hG; cases hG
      · exact hJ0 m rfl
    | rat q =>
      refine ⟨0#64, hRdX0.1, ?_⟩
      fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
      obtain ⟨mQ, hSubQ, hn, _, hQCells, hDenN, _⟩ := hRdX0.2.2
      refine ⟨hn, loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells)), ?_⟩
      fbranch hZero _hNz
      · have hq0 : q = 0 := by
          have hn0 : q.num = 0 := (bigInt_denotes_zero_iff_te hDenN).mp hZero
          exact Rat.ext hn0 (by
            have h1 := q.reduced; rw [hn0] at h1; simpa using h1)
        have hmSl :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr (.rat q) R ⋆ _) m)
        refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar, cs, _, hst, har, by framecalc using hmSl, fun ar1 m1 har1 hE1 hm1 => ?_⟩
        dsimp only; wp_unfold
        refine hSucc st ar1 cs (.rat 1) emp m1 (CaStep.of_arena hst har1 hE1) trivial
          (caFieldScale_zero hcsWf) (fun _ => ?_) (by framecalc using hm1)
        have hzx0 : zx = (0, 0) := by
          simp only [caDen, hq0, CReal.ofRat_zero] at hDenX; exact (Option.some.inj hDenX).symm
        rw [hzx0, hT.caComplexExp_zero]; simp [caDen, CReal.ofRat_one]
      · exact hJ0 m rfl
  -- Inside `J0`: alloc `ipi`, `pi_c`, `ratio`
  cases hm0; simp only [Blocks.get]; wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm),
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun ipi ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun piC ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun ratio ar3 m3 har3 hE3 hm3 => ?_)
  have hE03 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3)
  have hStep03 := CaStep.of_arena (cs := cs) hst har3 hE03
  have hFailA : Q (0#64, ()) m3 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
      (by framecalc using hm3 : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m3)
    exact hFail st ar3 cs _ m3 hStep03 (by framecalc using s1)
  fbranch hipi0 hipiNz; · exact hFailA
  fbranch hpi0 hpiNz; · exact hFailA
  fbranch hrat0 hratNz; · exact hFailA
  simp only [show ipi ≠ 0#64 from hipiNz, show piC ≠ 0#64 from hpiNz,
    show ratio ≠ 0#64 from hratNz, ↓reduceIte] at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
      CaUnaryPre L st cs resPtr xPtr x R) m3 := by
    have s1 :=
      sep_mono (P' := CaFullSlot ipi) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using hm3 : (region ipi 144 ⋆ _) m3)
    have s2 :=
      sep_mono (P' := CaFullSlot piC) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s1 : (region piC 144 ⋆ _) m3)
    have s3 :=
      sep_mono (P' := CaFullSlot ratio) (fun _ h => caHdrSlot_to_caFullSlot h)
        (by framecalc using s2 : (region ratio 144 ⋆ _) m3)
    framecalc using s3
  -- Join `J1`: Step 2 (`while (k < ctx->ext_len)`) + Step 3 (`ca_ctx_ext_find_or_add_unary(EXP)`)
  refine wp_join0 (fun m1 => ∃ st1 ar1 cs1, CaStep st st1 ar ar1 cs cs1 ∧
      (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
       CaUnaryPre L st1 cs1 resPtr xPtr x R) m1)
    (fun _ m1 ⟨st1, ar1, cs1, hSt1, hm1⟩ => ?_)
    (fun J1 hJ1 =>
      caExpSingle_try_ipi Γ hT hI hPi hMul hDiv hRoot hst har3 hE03 hcsWf hwfX hDenX hm3Sl
        hFail (fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' =>
          hSucc st' ar' cs' xr P m' hSt' hwfR hscR (fun _ => hDenR) hm')
        (fun st' ar' cs' m' hSt' hm' => hJ1 m' ⟨st', ar', cs', hSt', hm'⟩))
  -- Inside `J1`: `while (k < ctx->ext_len)` with measure `L.extCap - k`
  simp only [Blocks.get]
  let InvK : Nat × PoolState × ArenaState × CaCtxState → Prop := fun ⟨k, stK, arK, csK⟩ =>
    k ≤ L.extCap ∧ CaStep st stK ar arK cs csK
  let MemK : Nat × PoolState × ArenaState × CaCtxState → Mem 64 → Prop := fun ⟨_, stK, arK, csK⟩ =>
    CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
    CaUnaryPre L stK csK resPtr xPtr x R
  refine wp_while_record (α := Nat × PoolState × ArenaState × CaCtxState)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => L.extCap - s.1) InvK MemK emp
    (fun Jk hJk => by
      wp_unfold
      exact hJk (0, st1, ar1, cs1) m1 ⟨Nat.zero_le _, hSt1⟩
        (by dsimp only [MemK]; framecalc using hm1))
    (fun Jk ⟨k, stK, arK, csK⟩ mlK ⟨hkLeCap, hStepK⟩ hmlK ihK => ?_)
  simp only [Blocks.get]; wp_unfold; dsimp only [MemK] at hmlK
  have hcsKWf : csK.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)).1
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    have : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenNat : (BitVec.ofNat 64 csK.exts.length).toNat = csK.exts.length := by
    have : csK.exts.length ≤ L.extCap := hcsKWf.2.1; have : L.extCap < 2 ^ 24 := hcsKWf.1.2.2.2.2.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨BitVec.ofNat 64 csK.exts.length, caCtxFullAt_load_extLen (by framecalc using hmlK), ?_⟩
  fbranch hkLt hkGe
  · -- Loop body (`k < csK.exts.length`)
    have hkLtLen : k < csK.exts.length := by rw [hkNat, hlenNat] at hkLt; exact hkLt
    have hk1LeCap : k + 1 ≤ L.extCap := by have := hcsKWf.2.1; omega
    obtain ⟨_, hUnpK⟩ :=
      caCtxFullAt_unpack (by framecalc using hmlK : (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)
    obtain ⟨_, hEK⟩ := caExtArrayAt_split_sm hkLtLen
      (by framecalc using hUnpK : (CaExtArrayAt stK L.extsPtr csK.exts ⋆ _) mlK)
    let ek := csK.exts[k]'hkLtLen
    have hGetEK : csK.exts[k]? = some ek := List.getElem?_eq_getElem hkLtLen
    refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hmlK), ?_⟩
    rw [bv64_mul_224_sm]
    unfold CaExtFullAt at hEK
    obtain ⟨mE, mOE, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hEK
    have hSubE : memSub mE mlK := by rw [← huE]; exact memSub_union_left hdE
    have hldTag : loadVal mlK i64 (L.extsPtr + BitVec.ofNat 64 (224 * k)) =
      some (caExtTag ek.kind) :=
      loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
    -- Join `Jnext` (`k = k + 1`)
    refine wp_join0 (fun mN => ∃ stN arN csN, CaStep st stN ar arN cs csN ∧
        (CaCtxFullAt L ctx stN arN csN ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
         CaUnaryPre L stN csN resPtr xPtr x R) mN)
      (fun _ mN ⟨stN, arN, csN, hStN, hmN⟩ => by
        simp only [Blocks.get]; wp_unfold
        rw [bv64_ofNat_add_one (by have := hcsKWf.1.2.2.2.2.1; omega)]
        exact ihK (k + 1, stN, arN, csN) mN (by dsimp only; omega) ⟨hk1LeCap, hStN⟩
          (by dsimp only [MemK]; framecalc using hmN))
      (fun Jnext hJnext => ?_)
    -- Join `Jlog` (`LOG2` or `LOG && arg_idx != NO_ARG`)
    refine wp_join0 (fun mL => mlK = mL ∧ (ek.kind = .constLog2 ∨
        ∃ arg aidx argE, ek.kind = .logOf arg ∧ ek.argIdx = some aidx ∧
          csK.args[aidx]? = some argE ∧ CaElemWf csK argE ∧
          caFieldScale csK (caElemFieldIdx argE) = 1 ∧ caDen csK.toRef argE = some arg))
      (fun _ mL ⟨hmL, hKindL⟩ => by
        cases hmL; simp only [Blocks.get]
        exact caExpSingle_try_log Γ hT hSetGen hDiv hCmp hSetSi hPowSi hStepK hcsWf hcsKWf
          hwfX hDenX hkLtLen hGetEK hKindL (by framecalc using hmlK) hFail hSucc
          (fun stN arN csN mN hStN hmN => hJnext mN ⟨stN, arN, csN, hStN, hmN⟩))
      (fun Jlog hJlog => ?_)
    wp_unfold
    refine ⟨caExtTag ek.kind, hldTag, ?_⟩
    fbranch hTag2 hTagNe2
    · have hL2 : ek.kind = .constLog2 := by cases hK : ek.kind <;> simp [caExtTag, hK] at hTag2; rfl
      exact hJlog mlK ⟨rfl, Or.inl hL2⟩
    -- Else: join `Jexp` (for `EXP && arg_idx != NO_ARG`), entry checks `LOG && arg_idx != NO_ARG`
    refine wp_join0 (fun mE0 => mlK = mE0) (fun _ mE0 hmE0 => by
      cases hmE0; simp only [Blocks.get]
      refine wp_join0 (fun mD => ∃ stN arN csN, CaStep st stN ar arN cs csN ∧
          (CaCtxFullAt L ctx stN arN csN ⋆ CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio ⋆
           CaUnaryPre L stN csN resPtr xPtr x R) mD)
        (fun _ mD hD => by simp only [Blocks.get]; wp_unfold; exact hJnext mD hD)
        (fun JexpExit hJexpExit => by
          wp_unfold; refine ⟨caExtTag ek.kind, hldTag, ?_⟩
          fbranch hTag3 hTagNe3
          · have hEx : ∃ arg, ek.kind = .expOf arg := by
              have heWf := (hcsKWf.2.2.2.2.2.1 k hkLtLen).2.2
              change (match ek.kind with
                | .qqbar _ _ | .constPi | .constLog2 => _
                | .expOf _ | .logOf _ | .sqrtOf _ => _
                | .atanOf _ | .atanhOf _ => False) at heWf
              cases hK : ek.kind <;> simp [caExtTag, hK] at hTag3 heWf
              exact ⟨_, rfl⟩
            obtain ⟨arg, hExpEq⟩ := hEx
            have heWf := (hcsKWf.2.2.2.2.2.1 k hkLtLen).2.2; rw [hExpEq] at heWf
            obtain ⟨aidx, argE, hAI, hGetArg, hwfArg, hscArg, hDenArg, _⟩ := heWf
            rw [hAI] at hECells; dsimp only at hECells
            have hldAI : loadVal mlK i64 (L.extsPtr + BitVec.ofNat 64 (224 * k) + 16#64) =
                some (BitVec.ofNat 64 aidx) :=
              loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
            refine ⟨BitVec.ofNat 64 aidx, hldAI, ?_⟩
            fbranch _hHasA hNoA; rotate_left
            · exact hJexpExit mlK ⟨stK, arK, csK, hStepK, by framecalc using hmlK⟩
            exact caExpSingle_try_exp Γ hT hDiv hCmp hSetGen hPowSi hStepK hcsWf hcsKWf
              hwfX hDenX hkLtLen hGetEK hExpEq hAI hGetArg hwfArg hscArg hDenArg
              (by framecalc using hmlK) hFail
              (fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' =>
                hSucc st' ar' cs' xr P m' hSt' hwfR hscR (fun _ => hDenR) hm')
              (fun stN arN csN mN hStN hmN => hJexpExit mN ⟨stN, arN, csN, hStN, hmN⟩)
          · exact hJexpExit mlK ⟨stK, arK, csK, hStepK, by framecalc using hmlK⟩))
      (fun Jexp hJexp => by
        wp_unfold; refine ⟨caExtTag ek.kind, hldTag, ?_⟩
        fbranch hTag4 hTagNe4
        · have hLg : ∃ arg, ek.kind = .logOf arg := by
            have heWf := (hcsKWf.2.2.2.2.2.1 k hkLtLen).2.2
            change (match ek.kind with
              | .qqbar _ _ | .constPi | .constLog2 => _
              | .expOf _ | .logOf _ | .sqrtOf _ => _
              | .atanOf _ | .atanhOf _ => False) at heWf
            cases hK : ek.kind <;> simp [caExtTag, hK] at hTag4 heWf
            exact ⟨_, rfl⟩
          obtain ⟨arg, hLogEq⟩ := hLg
          have heWf := (hcsKWf.2.2.2.2.2.1 k hkLtLen).2.2; rw [hLogEq] at heWf
          obtain ⟨aidx, argE, hAI, hGetArg, hwfArg, hscArg, hDenArg, _⟩ := heWf
          rw [hAI] at hECells; dsimp only at hECells
          have hldAI : loadVal mlK i64 (L.extsPtr + BitVec.ofNat 64 (224 * k) + 16#64) =
              some (BitVec.ofNat 64 aidx) :=
            loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
          refine ⟨BitVec.ofNat 64 aidx, hldAI, ?_⟩
          fbranch _hHasA hNoA; rotate_left; · exact hJexp mlK rfl
          exact hJlog mlK
            ⟨rfl, Or.inr ⟨arg, aidx, argE, hLogEq, hAI, hGetArg, hwfArg, hscArg, hDenArg⟩⟩
        · exact hJexp mlK rfl)
  -- Loop exit: alloc `arg`, unscale Vieta / copy, alloc `eslot`, `find_or_add_unary`, `set_ext_gen`
  ·
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStepK.2.2.1 rfl 144#64 rfl (by decide)
      (by framecalc using hmlK) (fun arg arA mA harA hEA hmA => ?_)
    have hStepKA := CaStep.trans hStepK (CaStep.of_arena hStepK.1 harA hEA)
    fbranch harg0 hargNz
    · have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hmA : (CaUnaryPre L stK csK resPtr xPtr x R ⋆ _) mA)
      exact hFail stK arA csK _ mA hStepKA (by framecalc using s1)
    simp only [show arg ≠ 0#64 from hargNz, ↓reduceIte] at hmA
    have hmASl := sep_mono (P' := CaFullSlot arg) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hmA : (region arg 144 ⋆ _) mA)
    refine wp_join0 (fun mU => ∃ stU arU csU argE PU, CaStep st stU ar arU cs csU ∧
        CaElemWf csU argE ∧ caFieldScale csU (caElemFieldIdx argE) = 1 ∧
        caDen csU.toRef argE = some zx ∧
        (CaCtxFullAt L ctx stU arU csU ⋆ CaFullAt stU arg argE ⋆ PU ⋆
         CaUnaryPre L stU csU resPtr xPtr x R) mU)
      (fun _ mU ⟨stU, arU, csU, argE, PU, hStepU, hwfArg, hscArg, hDenArg, hmU⟩ => ?_)
      (fun Jarg hJarg =>
        caExpSingle_unscale_wp Γ hAlloc hFieldFromExts hLift hCopy hStepKA hcsKWf
          (caElemWf_mono_ctx hStepK.2.2.2.2.1 hwfX) hNotSp
          (caDen_mono_ctx hcsWf hStepK.2.2.2.2.1 hDenX)
          (P0 := CaFullSlot ipi ⋆ CaFullSlot piC ⋆ CaFullSlot ratio)
          (by framecalc using hmASl) hFail
          (fun stU arU csU argE PU mU hStU hwfA hscA hDenA hmU =>
            hJarg mU ⟨stU, arU, csU, argE, PU, hStU, hwfA, hscA, hDenA, hmU⟩))
    simp only [Blocks.get]
    refine wp_ca_arena_alloc_opt (al := 8) hAlloc hStepU.2.2.1 rfl 8#64 rfl (by decide)
      (by framecalc using hmU) (fun eslot ar2 m2 har2 hE2 hm2 => ?_)
    have hStep02 := CaStep.trans hStepU (CaStep.of_arena hStepU.1 har2 hE2)
    fbranch hes0 hesNz
    · have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm2 : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) m2)
      exact hFail stU ar2 csU _ m2 hStep02 (by framecalc using s1)
    simp only [show eslot ≠ 0#64 from hesNz, ↓reduceIte] at hm2
    obtain ⟨mEs, mOEs, huEs, hdEs, hEs, hOEs⟩ :=
      sep_iff.mp (by framecalc using hm2 : (region eslot 8 ⋆ _) m2)
    obtain ⟨wEs, hwEs⟩ := region8_to_cell64 hEs
    have hm2C := sep_iff.mpr ⟨mEs, mOEs, huEs, hdEs, hwEs, hOEs⟩
    have hFindPre : (CaCtxFullAt L ctx stU ar2 csU ⋆ cell64 eslot wEs ⋆
        CaReadPre L stU csU arg argE
          (CaFullAt stU arg argE ⋆ PU ⋆ CaUnaryPre L stU csU resPtr xPtr x R)) m2 := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm2C :
        ((CaCtxFullAt L ctx stU ar2 csU ⋆ cell64 eslot wEs) ⋆
         (CaFullAt stU arg argE ⋆ PU ⋆ CaUnaryPre L stU csU resPtr xPtr x R)) m2)
      have ht : ((CaCtxFullAt L ctx stU ar2 csU ⋆ cell64 eslot wEs) ⋆
          CaReadPre L stU csU arg argE
            (CaFullAt stU arg argE ⋆ PU ⋆ CaUnaryPre L stU csU resPtr xPtr x R)) m2 :=
        sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨Or.inl (caFullAt_to_caReads (by framecalc using hO)), hO⟩⟩
      framecalc using ht
    refine wp_call_spec hFindUnary ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stU, ar2, csU, wEs, argE, zx, _, hStep02.1, har2, Or.inl rfl, hwfArg, hscArg,
      hDenArg, hFindPre,
      fun rc3 ar3 cs3 eidx m3 hrc3 har3 hE3 hcs3 hCQ3 hLN3 => ?_⟩
    have hStep03 : CaStep st stU ar ar3 cs cs3 :=
      CaStep.trans hStep02 ⟨hStep02.1, PoolState.Extends.refl stU, har3, hE3, hcs3, hCQ3,
        fun hln => hLN3 hln (fun h => absurd h (by decide))⟩
    dsimp only; refine ⟨fun h13 hExtE hm3 => ?_, fun h03 hm3 => ?_⟩
    · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
      wp_unfold
      obtain ⟨ent, hGetE, hKindE⟩ := hExtE
      simp only [show (3 : BitVec 64) = 3#64 from rfl, ↓reduceIte] at hKindE
      refine ⟨BitVec.ofNat 64 eidx, loadVal_cell64 (by framecalc using hm3), ?_⟩
      have hcs3Wf : cs3.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hm3 : (CaCtxFullAt L ctx stU ar3 cs3 ⋆ _) m3)).1
      have heIdxLt : eidx < cs3.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
      have heIdxBv : (BitVec.ofNat 64 eidx).toNat = eidx := by
        have : cs3.exts.length ≤ L.extCap := hcs3Wf.2.1
        have : L.extCap < 2 ^ 24 := hcs3Wf.1.2.2.2.2.1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hm3Res :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm3 : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) m3)
      refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stU, ar3, cs3, _, hStep03.1, har3, by framecalc using hm3Res,
        fun rc4 st4 ar4 cs4 xr m4 hrc4 hStep4 hExts4 => ?_⟩
      have hStep04 := CaStep.trans hStep03 hStep4
      dsimp only; refine ⟨fun h14 hwfR hscR hDenR hm4 => ?_, fun h04 hm4 => ?_⟩
      · subst h14; wp_unfold
        refine hSucc st4 ar4 cs4 xr _ m4 hStep04 hwfR hscR (fun _ => ?_)
          (by framecalc using hm4)
        rw [hDenR ent (by rw [hExts4, heIdxBv]; exact hGetE), hKindE]; rfl
      · subst h04; wp_unfold; exact hFail st4 ar4 cs4 _ m4 hStep04 (by framecalc using hm4)
    · subst h03; fbranch _hok3 hbad3
      · wp_unfold
        have hm3Res :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm3 : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) m3)
        exact hFail stU ar3 cs3 _ m3 hStep03 (by framecalc using hm3Res)
      · exact absurd rfl hbad3

#assert_std3 ca_exp_single_wp

end

end LeanQbe.T.Examples.Flint.Proofs
