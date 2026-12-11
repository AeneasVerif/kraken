/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewton
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyComposed
public import LeanQbe.T.Examples.Flint.Proofs.QqbarNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT Composed Pow & Op (`Flint/Proofs/FmpzPolyComposedOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `35` (`fmpz_poly_composed_pow_monic`) and `36` (`fmpz_poly_composed_op_monic`).
-/

set_option autoImplicit false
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
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
public section
/-- Parametric `fmpz_poly_power_sums_naive` contract preserving `PM` at `pPtr`. -/
@[expose] def fmpzPolyPowerSumsNaivePSpec (pPtr : BitVec 64) (M : FmpzPoly)
    (PM : PoolState → Mem 64 → Prop) : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, psPtr, monicPtr, maxK, ()) m Q _ =>
    monicPtr = pPtr ∧ ∃ (st : PoolState) (psWs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ maxK.toNat + 1 ≤ psWs.length ∧ psWs.length < 2 ^ 58 ∧
      (BiPool.At poolPtr st ⋆ array64 psPtr psWs ⋆ PM st ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (psWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → psWs'.length = psWs.length →
        (rc = 1#64 → 2 ≤ M.length → ∀ psZs : List Int, psZs.length = maxK.toNat + 1 →
          BigIntListDenotes st' (psWs'.take (maxK.toNat + 1)) psZs →
          (∀ k, k ≤ maxK.toNat → psZs.getD k 0 = zPolyPowerSumSpec M k) →
          (BiPool.At poolPtr st' ⋆ array64 psPtr psWs' ⋆ PM st' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ array64 psPtr psWs' ⋆ PM st' ⋆ R) m' → Q (0#64, ()) m')
/-- Parametric `fmpz_poly_power_sums_to_poly` contract at `rPtr`. -/
@[expose] def fmpzPolyPowerSumsToPolyPSpec (rPtr : BitVec 64) (PRzPre : Mem 64 → Prop)
    (PRzPost : PoolState → FmpzPoly → Mem 64 → Prop) : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, psPtr, deg, ()) m Q _ =>
    outPtr = rPtr ∧ ∃ (st : PoolState) (psHs : List (BitVec 64)) (psZs : List Int)
      (R : Mem 64 → Prop),
      st.Wf ∧ 1 ≤ deg.toNat ∧ deg.toNat + 1 ≤ psHs.length ∧ psHs.length < 2 ^ 58 ∧
      psZs.length = deg.toNat + 1 ∧ BigIntListDenotes st (psHs.take (deg.toNat + 1)) psZs ∧
      (BiPool.At poolPtr st ⋆ PRzPre ⋆ array64 psPtr psHs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∀ Out : FmpzPoly, Out.length = deg.toNat + 1 → Out.getD deg.toNat 0 = 1 →
          (∀ k, 1 ≤ k → k ≤ deg.toNat →
            let acc := psZs.getD k 0 + zPolyIntSumSpec (fun j =>
              Out.getD (deg.toNat - (j + 1)) 0 * psZs.getD (k - (j + 1)) 0) (k - 1)
            Out.getD (deg.toNat - k) 0 = (-acc).ediv (k : Int)) →
          (BiPool.At poolPtr st' ⋆ PRzPost st' Out ⋆ array64 psPtr psHs ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (BiPool.At poolPtr st' ⋆ PRzPre ⋆ array64 psPtr psHs ⋆ R) m' → Q (0#64, ()) m')
/-- Parametric in-place `fmpz_poly_mulmod_monic` contract preserving `PM` at `pPtr`. -/
@[expose] def fmpzPolyMulmodMonicInplaceAPSpec (pPtr : BitVec 64) (M : FmpzPoly)
    (PM : PoolState → Mem 64 → Prop) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, monicPtr, ()) m Q _ =>
    monicPtr = pPtr ∧ ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
      (A B : FmpzPoly) (aHs bHs : List (BitVec 64)) (R : Mem 64 → Prop),
      resPtr = aPtr ∧ st.Wf ∧ ar.Wf ∧ 2 ≤ M.length ∧ zPolyLead M = 1 ∧
      let d := M.length - 1
      aHs.length = d ∧ bHs.length = d ∧ A.length = d ∧ B.length = d ∧
      BigIntListDenotes st aHs A ∧ BigIntListDenotes st bHs B ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ array64 aPtr aHs ⋆
       array64 bPtr bHs ⋆ PM st ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (aHs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → aHs'.length = d →
        (rc = 1#64 → ∀ Res Qp : FmpzPoly, Res.length = d → BigIntListDenotes st' aHs' Res →
          zPolyMul A B = zPolyAdd (zPolyMul Qp M) Res →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
           array64 bPtr bHs ⋆ PM st' ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar ⋆ array64 aPtr aHs' ⋆
          array64 bPtr bHs ⋆ PM st' ⋆ R) m' → Q (0#64, ()) m')
/-! ## 1. `fmpz_poly_composed_pow_monic` (`35`) -/
private abbrev powDotExpr (pool paP curP okK : BitVec 64) (d : Nat) (JBrk : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]]) (fun Js_6 => Blocks.cons (fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                args := (Arg.var p.2.1, Arg.var (BitVec.ofNat 64 d), ()) } fun p_48 =>
    Expr.jnz (Arg.var p_48.1)
      (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p_49 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p.2.1, Arg.imm 1, ()) } fun p =>
         Expr.jump Js_6.1 (Arg.var p_49.2.1, Arg.var p.1, ())) Blocks.nil)
         fun Js_7 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p.2.1, Arg.imm 8, ()) } fun p_49 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var curP, Arg.var p_49.1, ()) } fun p_50 =>
         Expr.load i64 (Arg.var p_50.1) fun ld_6 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                     args := (Arg.var ld_6, Arg.imm 1, ()) } fun p_51 =>
         Expr.jnz (Arg.var p_51.1)
           (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.2.1, Arg.imm 8, ()) } fun p_52 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var paP, Arg.var p_52.1, ()) } fun p_53 =>
            Expr.load i64 (Arg.var p_53.1) fun ld_7 =>
            Expr.let_ { sig := [i64, i64],
                        code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                        args := (Arg.var ld_7, Arg.imm 1, ()) } fun p_54 =>
            Expr.jnz (Arg.var p_54.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p.2.1, Arg.imm 8, ()) } fun p_55 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var curP, Arg.var p_55.1, ()) } fun p_56 =>
               Expr.load i64 (Arg.var p_56.1) fun ld_8 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p.2.1, Arg.imm 8, ()) } fun p_57 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var paP, Arg.var p_57.1, ()) } fun p_58 =>
               Expr.load i64 (Arg.var p_58.1) fun ld_9 =>
               Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                 (Arg.var pool, Arg.var ld_8, Arg.var ld_9, ()) fun p_59 =>
               Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_60 =>
                 Expr.let_ { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                             args := (Arg.var p_60.1, Arg.imm 0, ()) } fun p_61 =>
                 Expr.jnz (Arg.var p_61.1)
                   (Expr.jump JBrk (Arg.imm 0, Arg.var p_60.1, Arg.var p.2.1, ()))
                   (Expr.jump Js_7.1 (Arg.var okK, Arg.var p_60.1, ()))) Blocks.nil)
                 fun Js =>
                 Expr.let_ { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                             args := (Arg.var p_59.1, Arg.imm 0, ()) } fun p_60 =>
                 Expr.jnz (Arg.var p_60.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                   (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_add"
                     (Arg.var pool, Arg.var p.1, Arg.var p_59.1, ()) fun p =>
                    Expr.jump Js.1 (Arg.var p.1, ())))
              (Expr.jump Js_7.1 (Arg.var okK, Arg.var p.1, ())))
           (Expr.jump Js_7.1 (Arg.var okK, Arg.var p.1, ())))
      (Expr.jump JBrk (Arg.var okK, Arg.var p.1, Arg.var p.2.1, ()))) Blocks.nil)
    (fun Js => Expr.jump Js.1 (Arg.imm 1, Arg.imm 0, ()))
/-- Parameterized `CompPowHeap` supporting both raw and `WithDom` `rz`/`monic` predicates. -/
abbrev CompPowHeapP (ctx pool arena paP psP accP pwrP curP : BitVec 64)
    (st : PoolState) (ar arF : ArenaState) (paWs psWs accWs pwrWs curWs : List (BitVec 64))
    (PRzPre : Mem 64 → Prop) (PM : PoolState → Mem 64 → Prop) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  FlintPolyCtxPtrs ctx pool arena st arF ⋆ (array64 paP paWs ⋆ array64 psP psWs ⋆
  array64 accP accWs ⋆ array64 pwrP pwrWs ⋆ array64 curP curWs ⋆ MemDom ar.retired ⋆
  PRzPre ⋆ PM st ⋆ R)
private theorem comp_pow_release_ptrs {ctx pool arena paP psP accP pwrP curP : BitVec 64}
    {stE : PoolState} {ar arF : ArenaState} {d : Nat}
    {paE psE accE pwrE curE : List (BitVec 64)} {OutP : Mem 64 → Prop} {mE : Mem 64}
    (hd58 : d < 2 ^ 58)
    (hInvF : CompArenaFrameInv ar arF
      (fun k => inRange paP (8 * d) k ∨ inRange psP (8 * (d + 1)) k ∨
        inRange accP (8 * d) k ∨ inRange pwrP (8 * d) k ∨ inRange curP (8 * d) k))
    (hl1 : paE.length = d) (hl2 : psE.length = d + 1) (hl3 : accE.length = d)
    (hl4 : pwrE.length = d) (hl5 : curE.length = d)
    (hmE : (FlintPolyCtxPtrs ctx pool arena stE arF ⋆ array64 paP paE ⋆ array64 psP psE ⋆
      array64 accP accE ⋆ array64 pwrP pwrE ⋆ array64 curP curE ⋆ MemDom ar.retired ⋆ OutP) mE) :
    storeOk mE i64 (arena + 8#64) ∧ (FlintPolyCtxPtrs ctx pool arena stE ar ⋆ OutP)
      (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hctxE := flintPolyCtxPtrs_unpack
    (by framecalc using hmE : (FlintPolyCtxPtrs ctx pool arena stE arF ⋆ _) mE)
  obtain ⟨hstTop, hmRel⟩ := comp_arena_release_of_inv (arenaPtr := arena) (m := mE) hInvF (by
    have h1 := array64_to_memDom_sep (by omega) hl1
      (by framecalc using hctxE : (array64 paP paE ⋆ _) mE)
    have h2 := array64_to_memDom_sep (by omega) hl2
      (by framecalc using h1 : (array64 psP psE ⋆ _) mE)
    have h3 := array64_to_memDom_sep (by omega) hl3
      (by framecalc using h2 : (array64 accP accE ⋆ _) mE)
    have h4 := array64_to_memDom_sep (by omega) hl4
      (by framecalc using h3 : (array64 pwrP pwrE ⋆ _) mE)
    have h5 := array64_to_memDom_sep (by omega) hl5
      (by framecalc using h4 : (array64 curP curE ⋆ _) mE)
    have h6 := memDom_merge (by
      framecalc using h5 : (MemDom (inRange pwrP (8 * d)) ⋆ MemDom (inRange curP (8 * d)) ⋆ _) mE)
    have h7 := memDom_merge (by framecalc using h6 : (MemDom (inRange accP (8 * d)) ⋆ _ ⋆ _) mE)
    have h8 := memDom_merge
      (by framecalc using h7 : (MemDom (inRange psP (8 * (d + 1))) ⋆ _ ⋆ _) mE)
    have h9 := memDom_merge (by framecalc using h8 : (MemDom (inRange paP (8 * d)) ⋆ _ ⋆ _) mE)
    framecalc using h9)
  exact ⟨hstTop, flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := stE) (ar := ar) (m := storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
    (by framecalc using hmRel)⟩
private theorem comp_pow_dot_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    {ctx pool arena paP psP accP pwrP curP okK : BitVec 64}
    {st st1 stL stK : PoolState} {ar arF : ArenaState} {d : Nat}
    {paWs1 psK accL pwrL curK : List (BitVec 64)} {paZs curZK : FmpzPoly}
    {PRzPre : Mem 64 → Prop} {PM : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {mK : Mem 64} {JBrk : Cont [i64, i64, i64]}
    (hPMm : ∀ {s1 s2 m'}, s1.Extends s2 → PM s1 m' → PM s2 m')
    (hd58 : d < 2 ^ 58) (hdNat : (BitVec.ofNat 64 d).toNat = d)
    (hokK1 : okK = 1#64) (hwfK : stK.Wf)
    (hExt0K : st.Extends stK) (hExt1K : st1.Extends stK) (hExtLK : stL.Extends stK)
    (hpaLen : paWs1.length = d) (hpaZLen : paZs.length = d)
    (hcurKL : curK.length = d) (hcurZKL : curZK.length = d)
    (hpaDen : BigIntListDenotes st1 paWs1 paZs)
    (hdCurK : BigIntListDenotes stK curK curZK)
    (hmK : CompPowHeapP ctx pool arena paP psP accP pwrP curP stK ar arF
      paWs1 psK accL pwrL curK PRzPre PM R mK)
    (hBrk : ∀ (okB sB jB : BitVec 64) (stB : PoolState) (mB : Mem 64),
      stB.Wf → st.Extends stB → st1.Extends stB → stL.Extends stB → stK.Extends stB →
      (okB = 0#64 ∨ okB = 1#64) →
      (okB = 1#64 → BigInt.Denotes stB sB (intSum (fun r => curZK.getD r 0 * paZs.getD r 0) d)) →
      CompPowHeapP ctx pool arena paP psP accP pwrP curP stB ar arF
        paWs1 psK accL pwrL curK PRzPre PM R mB →
      JBrk (okB, sB, jB, ()) mB) :
    wp Γ Q X (powDotExpr pool paP curP okK d JBrk) mK := by
  fwhile_vars (μ := fun _ j => d - j.toNat)
    (inv := fun s j mJ =>
      ∃ stJ : PoolState,
        stJ.Wf ∧ st.Extends stJ ∧ st1.Extends stJ ∧ stL.Extends stJ ∧ stK.Extends stJ ∧
        j.toNat ≤ d ∧
        BigInt.Denotes stJ s (intSum (fun r => curZK.getD r 0 * paZs.getD r 0) j.toNat) ∧
        CompPowHeapP ctx pool arena paP psP accP pwrP curP stJ ar arF
          paWs1 psK accL pwrL curK PRzPre PM R mJ)
  · rintro ⟨stJ, hwfJ, hExt0J, hExt1J, hExtLJ, hExtKJ, hjle, hdsJ, hmJ⟩
    fbranch hjlt hjge
    · rw [hdNat] at hjlt; have hj1 := comp_bv64_add1 (x := j) (by omega)
      have hldCj : loadVal mJ i64 (curP + j * 8#64) = some (curK[j.toNat]'(by omega)) :=
        array64_load_idx (by omega) (by unfold CompPowHeapP at hmJ; framecalc using hmJ)
      have hldPaj : loadVal mJ i64 (paP + j * 8#64) = some (paWs1[j.toNat]'(by omega)) :=
        array64_load_idx (by omega) (by unfold CompPowHeapP at hmJ; framecalc using hmJ)
      have hdCj : BigInt.Denotes stJ (curK[j.toNat]'(by omega)) (curZK.getD j.toNat 0) := by
        rw [list_getD_lt (by omega)]; exact BigInt.Denotes.mono hExtKJ
          (BigIntListDenotes.getElem hdCurK j.toNat (by omega) (by omega))
      have hdPaj : BigInt.Denotes stJ (paWs1[j.toNat]'(by omega)) (paZs.getD j.toNat 0) := by
        rw [list_getD_lt (by omega)]; exact BigInt.Denotes.mono hExt1J
          (BigIntListDenotes.getElem hpaDen j.toNat (by omega) (by omega))
      fjoin_vars (inv := fun okDummy sN mN =>
        ∃ stN : PoolState,
          stN.Wf ∧ st.Extends stN ∧ st1.Extends stN ∧ stL.Extends stN ∧ stK.Extends stN ∧
          BigInt.Denotes stN sN (intSum (fun r => curZK.getD r 0 * paZs.getD r 0) (j.toNat + 1)) ∧
          CompPowHeapP ctx pool arena paP psP accP pwrP curP stN ar arF
            paWs1 psK accL pwrL curK PRzPre PM R mN)
      · rintro ⟨stN, hwfN, hExt0N, hExt1N, hExtLN, hExtKN, hdsN, hmN⟩
        exact hBack sN (j + 1#64) mN (by omega)
          ⟨stN, hwfN, hExt0N, hExt1N, hExtLN, hExtKN, by omega, by rw [hj1]; exact hdsN, hmN⟩
      · have hJStep := hJ; refine ⟨curK[j.toNat]'(by omega), hldCj, ?_⟩
        fbranch hcurNz hcur0
        · refine ⟨paWs1[j.toNat]'(by omega), hldPaj, ?_⟩
          fbranch hpaNz hpa0
          · have hctxJ := flintPolyCtxPtrs_unpack hmJ
            refine ⟨curK[j.toNat]'(by omega), hldCj, paWs1[j.toNat]'(by omega), hldPaj, ?_⟩
            refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stJ, curZK.getD j.toNat 0, paZs.getD j.toNat 0, _, hwfJ, hdCj, hdPaj,
              by framecalc using hctxJ, ?_⟩
            dsimp only; intro tH stJ1 mJ1 hwfJ1 hExtJJ1 htRes hmJ1
            have hmJ1M := sep_mono (P' := PM stJ1) (fun _ => hPMm hExtJJ1)
              (by framecalc using hmJ1 : (PM stJ ⋆ _) mJ1)
            fjoin_vars (inv := fun s2 mJ2 =>
              ∃ stJ2 : PoolState, stJ2.Wf ∧ stJ.Extends stJ2 ∧
                (s2 = 0#64 ∨ BigInt.Denotes stJ2 s2
                  (intSum (fun r => curZK.getD r 0 * paZs.getD r 0) (j.toNat + 1))) ∧
                CompPowHeapP ctx pool arena paP psP accP pwrP curP stJ2 ar arF
                  paWs1 psK accL pwrL curK PRzPre PM R mJ2)
            · rintro ⟨stJ2, hwfJ2, hExtJJ2, hs2Res, hmJ2⟩; fbranch hs20 hs2Nz
              · exact hBrk 0#64 s2 j stJ2 mJ2 hwfJ2
                  (PoolState.Extends.trans hExt0J hExtJJ2)
                  (PoolState.Extends.trans hExt1J hExtJJ2)
                  (PoolState.Extends.trans hExtLJ hExtJJ2)
                  (PoolState.Extends.trans hExtKJ hExtJJ2)
                  (Or.inl rfl) (fun h => absurd h (by decide)) hmJ2
              · exact hJStep okK s2 mJ2 ⟨stJ2, hwfJ2,
                  PoolState.Extends.trans hExt0J hExtJJ2,
                  PoolState.Extends.trans hExt1J hExtJJ2,
                  PoolState.Extends.trans hExtLJ hExtJJ2,
                  PoolState.Extends.trans hExtKJ hExtJJ2,
                  hs2Res.resolve_left hs2Nz, hmJ2⟩
            · fbranch ht0 htNz
              · have hctxJ1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stJ1) (ar := arF) (m := mJ1) (by framecalc using hmJ1M)
                exact hJ 0#64 mJ1 ⟨stJ1, hwfJ1, hExtJJ1, Or.inl rfl,
                  by unfold CompPowHeapP; framecalc using hctxJ1⟩
              · refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stJ1, _, _, _, hwfJ1, BigInt.Denotes.mono hExtJJ1 hdsJ,
                  htRes.resolve_left htNz, by framecalc using hmJ1M, ?_⟩
                dsimp only; intro s2 stJ2 mJ2 hwfJ2 hExt12 hs2Res hmJ2
                have hmJ2M := sep_mono (P' := PM stJ2) (fun _ => hPMm hExt12)
                  (by framecalc using hmJ2 : (PM stJ1 ⋆ _) mJ2)
                have hctxJ2 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stJ2) (ar := arF) (m := mJ2) (by framecalc using hmJ2M)
                exact hJ s2 mJ2 ⟨stJ2, hwfJ2, PoolState.Extends.trans hExtJJ1 hExt12,
                  hs2Res.imp id (fun hd => by simpa [intSum] using hd),
                  by unfold CompPowHeapP; framecalc using hctxJ2⟩
          · exact hJStep okK s mJ ⟨stJ, hwfJ, hExt0J, hExt1J, hExtLJ, hExtKJ, by
              rw [intSum, (BigInt.Denotes.eq_one_iff hdPaj).mp hpa0, Int.mul_zero, Int.add_zero]
              exact hdsJ, hmJ⟩
        · exact hJStep okK s mJ ⟨stJ, hwfJ, hExt0J, hExt1J, hExtLJ, hExtKJ, by
            rw [intSum, (BigInt.Denotes.eq_one_iff hdCj).mp hcur0, Int.zero_mul, Int.add_zero]
            exact hdsJ, hmJ⟩
    · rw [hdNat] at hjge; have hjEq : j.toNat = d := by omega
      exact hBrk okK s j stJ mJ hwfJ hExt0J hExt1J hExtLJ hExtKJ (Or.inr hokK1)
        (fun _ => by rw [← hjEq]; exact hdsJ) hmJ
  · exact hJ 1#64 0#64 mK ⟨stK, hwfK, hExt0K, hExt1K, hExtLK, PoolState.Extends.refl stK,
      Nat.zero_le _, BigInt.Denotes.zero stK, hmK⟩
set_option maxHeartbeats 600000 in
private theorem comp_pow_traces_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    {ctx pool arena rz monic e paP psP accP pwrP curP okL : BitVec 64}
    {st st1 stL : PoolState} {ar arF : ArenaState} {d : Nat}
    {paWs1 psWs0 accL pwrL curWs0 : List (BitVec 64)} {paZs accZ M : FmpzPoly}
    {PRzPre : Mem 64 → Prop} {PRzPost : PoolState → FmpzPoly → Mem 64 → Prop}
    {PM : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64}
    {JAfter : Cont [i64, i64]}
    (hPMm : ∀ {s1 s2 m'}, s1.Extends s2 → PM s1 m' → PM s2 m')
    (hMulModAM : Γ.Has "fmpz_poly_mulmod_monic" (fmpzPolyMulmodMonicInplaceAPSpec monic M PM))
    (hPsToPolyR :
      Γ.Has "fmpz_poly_power_sums_to_poly" (fmpzPolyPowerSumsToPolyPSpec rz PRzPre PRzPost))
    (hmonM : zPolyIsMonic M) (hM2 : 2 ≤ M.length) (hd : d = M.length - 1)
    (hdGe2 : 2 ≤ d) (hd1_58 : d + 1 < 2 ^ 58) (hdNat : (BitVec.ofNat 64 d).toNat = d)
    (hePos : 1 ≤ e.toNat) (hok1 : okL = 1#64) (hwfL : stL.Wf)
    (hExt0L : st.Extends stL) (hExt1L : st1.Extends stL)
    (hpaLen1 : paWs1.length = d) (hpsLen0 : psWs0.length = d + 1)
    (haccLL : accL.length = d) (hpwrLL : pwrL.length = d) (hcurLen0 : curWs0.length = d)
    (hpaZLen : paZs.length = d) (haccZL : accZ.length = d)
    (hpaDen : BigIntListDenotes st1 paWs1 paZs) (hdAccL : BigIntListDenotes stL accL accZ)
    (hpaTraces : ∀ j, j < d →
      (paZs.getD j 0 : Rat) = qMatTrace (qMatPow (companionMat (zPolyToQ M)) j))
    (hEvAcc : ∀ i j, i < d → j < d →
      (evalMatPoly (companionMat (zPolyToQ M)) accZ d).get i j =
        (qMatPow (companionMat (zPolyToQ M)) e.toNat).get i j)
    (hInvF : CompArenaFrameInv ar arF
      (fun k => inRange paP (8 * d) k ∨ inRange psP (8 * (d + 1)) k ∨
        inRange accP (8 * d) k ∨ inRange pwrP (8 * d) k ∨ inRange curP (8 * d) k))
    (hmL : CompPowHeapP ctx pool arena paP psP accP pwrP curP stL ar arF
      paWs1 psWs0 accL pwrL curWs0 PRzPre PM R mL)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rz : FmpzPoly, 1 ≤ e.toNat → Rz.length = M.length → zPolyLead Rz = 1 →
        (Rz.map fun c : Int => (c : Rat)) =
          charpoly (qMatPowSpec (companionMatSpec (M.map fun c : Int => (c : Rat))) e.toNat) →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ PRzPost st' Rz ⋆ PM st' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ PRzPre ⋆ PM st' ⋆ R) m' →
        Q (0#64, ()) m'))
    (hAfter : ∀ (okF iEnd : BitVec 64) (mEnd : Mem 64),
      storeOk mEnd i64 (arena + 8#64) ∧
      Q (okF, ()) (storeMem mEnd i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      JAfter (okF, iEnd, ()) mEnd) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.imm 0, Arg.imm 8, ()) } fun p_39 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var psP, Arg.var p_39.1, ()) } fun p_40 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.imm 0, Arg.imm 8, ()) } fun p_41 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var paP, Arg.var p_41.1, ()) } fun p_42 =>
       Expr.load i64 (Arg.var p_42.1) fun ld_5 =>
       Expr.store (t := i64) (Arg.var ld_5) (Arg.var p_40.1)
         (Expr.group (sig := [[i64]]) (fun Js_4 => Blocks.cons (fun p_43 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                       args := (Arg.var p_43.1, Arg.var (BitVec.ofNat 64 d), ()) } fun p_44 =>
           Expr.jnz (Arg.var p_44.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_43.1, Arg.imm 8, ()) } fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var curP, Arg.var p.1, ()) } fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_43.1, Arg.imm 8, ()) } fun p_45 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var accP, Arg.var p_45.1, ()) } fun p_46 =>
              Expr.load i64 (Arg.var p_46.1) fun ld =>
              Expr.store (t := i64) (Arg.var ld) (Arg.var p.1)
                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var p_43.1, Arg.imm 1, ()) } fun p =>
                 Expr.jump Js_4.1 (Arg.var p.1, ())))
             (Expr.group (sig := [[i64, i64]]) (fun Js_5 => Blocks.cons (fun p_45 =>
               Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                 Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                   Expr.jump JAfter (Arg.var p.1, Arg.var p_43.1, ())) Blocks.nil) fun Js =>
                 Expr.let_ { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                             args := (Arg.var p_45.1, Arg.imm 0, ()) } fun p_47 =>
                 Expr.jnz (Arg.var p_47.1)
                   (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                     "fmpz_poly_power_sums_to_poly"
                     (Arg.var pool, Arg.var rz, Arg.var psP,
                      Arg.var (BitVec.ofNat 64 d), ()) fun p =>
                    Expr.jump Js.1 (Arg.var p.1, ()))
                   (Expr.jump Js.1 (Arg.var p_45.1, ()))) Blocks.nil) fun Js =>
               Expr.let_ { sig := [i64, i64],
                           code := OpCode.cmp CmpOp.ule i64 Ty.bool (by decide),
                           args := (Arg.var p_45.2.1, Arg.var (BitVec.ofNat 64 d), ()) } fun p_46 =>
               Expr.jnz (Arg.var p_46.1)
                 (Expr.let_ { sig := [i64, i64],
                              code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                              args := (Arg.var p_45.1, Arg.imm 0, ()) } fun p_47 =>
                  Expr.jnz (Arg.var p_47.1)
                    (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p_48 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p_45.2.1, Arg.imm 8, ()) } fun p_49 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var psP, Arg.var p_49.1, ()) } fun p_50 =>
                      Expr.store (t := i64) (Arg.var p_48.2.1) (Arg.var p_50.1)
                        (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p_45.2.1, Arg.imm 1, ()) } fun p_51 =>
                          Expr.jump Js_5.1 (Arg.var p.1, Arg.var p_51.1, ())) Blocks.nil) fun Js =>
                         Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                     args := (Arg.var p_48.1, Arg.imm 0, ()) } fun p_51 =>
                         Expr.jnz (Arg.var p_51.1)
                           (Expr.let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                                        args := (Arg.var p_45.2.1,
                                          Arg.var (BitVec.ofNat 64 d), ()) } fun p_52 =>
                            Expr.jnz (Arg.var p_52.1)
                              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                "fmpz_poly_mulmod_monic"
                                (Arg.var ctx, Arg.var curP, Arg.var curP, Arg.var accP,
                                 Arg.var monic, ()) fun p =>
                               Expr.let_ { sig := [i64, i64],
                                           code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                           args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                               Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                                 (Expr.jump Js.1 (Arg.var p_48.1, ())))
                              (Expr.jump Js.1 (Arg.var p_48.1, ())))
                           (Expr.jump Js.1 (Arg.var p_48.1, ())))) Blocks.nil)
                      fun Js => powDotExpr pool paP curP p_45.1 d Js.1)
                    (Expr.jump Js.1 ()))
                 (Expr.jump Js.1 ())) Blocks.nil)
               (fun Js => Expr.jump Js.1 (Arg.var okL, Arg.imm 1, ())))) Blocks.nil)
           (fun Js => Expr.jump Js.1 (Arg.imm 0, ())))) mL := by
  let CM := companionMat (zPolyToQ M)
  have hCMrows : CM.rows = d := by
    dsimp [CM, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [List.length_map]; omega
  have hCMsq : CM.rows = CM.cols := rfl
  have hExitFail : ∀ (stE : PoolState) (psE curE : List (BitVec 64)) (mE : Mem 64),
      stE.Wf → st.Extends stE → psE.length = d + 1 → curE.length = d →
      CompPowHeapP ctx pool arena paP psP accP pwrP curP stE ar arF
        paWs1 psE accL pwrL curE PRzPre PM R mE →
      storeOk mE i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
    intro stE psE curE mE hwfE hExtE hl2 hl5 hmE
    obtain ⟨hstTop, hmOut⟩ :=
      comp_pow_release_ptrs (d := d) (mE := mE) (Nat.lt_of_succ_lt hd1_58) hInvF
      hpaLen1 hl2 haccLL hpwrLL hl5 (by unfold CompPowHeapP at hmE; framecalc using hmE)
    exact ⟨hstTop, (hQ 0#64 stE _ (Or.inl rfl) hwfE hExtE).2 rfl (by framecalc using hmOut)⟩
  have hldPa0 : loadVal mL i64 (paP + 0#64 * 8#64) = some (paWs1[0]'(by omega)) :=
    array64_load_idx (m := mL) (xs := paWs1) (by change 0 < paWs1.length; omega)
      (by unfold CompPowHeapP at hmL; framecalc using hmL)
  obtain ⟨hsPs0, hmPs0⟩ := array64_store_idx (i := 0#64) (v := paWs1[0]'(by omega))
    (by change 0 < psWs0.length; omega)
    (by unfold CompPowHeapP at hmL; framecalc using hmL : (array64 psP psWs0 ⋆ _) mL)
  wp_unfold; refine ⟨paWs1[0]'(by omega), hldPa0, hsPs0, ?_⟩
  fwhile_vars (μ := fun i => d - i.toNat) (inv := fun i mC => ∃ curC : List (BitVec 64),
        i.toNat ≤ d ∧ curC.length = d ∧ curC.take i.toNat = accL.take i.toNat ∧
        CompPowHeapP ctx pool arena paP psP accP pwrP curP stL ar arF
          paWs1 (psWs0.set 0 (paWs1[0]'(by omega))) accL pwrL curC PRzPre PM R mC)
  · rintro ⟨curC, hileC, hcurCL, htkC, hmC⟩; fbranch hiltC higeC
    · rw [hdNat] at hiltC
      have hldAc : loadVal mC i64 (accP + i * 8#64) = some (accL[i.toNat]'(by omega)) :=
        array64_load_idx (m := mC) (xs := accL) (by omega)
          (by unfold CompPowHeapP at hmC; framecalc using hmC)
      obtain ⟨hstOk, hmC1⟩ := array64_store_idx (i := i) (v := accL[i.toNat]'(by omega))
        (by omega) (by unfold CompPowHeapP at hmC; framecalc using hmC : (array64 curP curC ⋆ _) mC)
      have hi1 := comp_bv64_add1 (x := i) (by omega)
      wp_unfold; refine ⟨accL[i.toNat]'(by omega), hldAc, hstOk,
        hBack (i + 1#64) _ (by rw [hi1]; omega)
        ⟨curC.set i.toNat (accL[i.toNat]'(by omega)), by rw [hi1]; omega, by simp [hcurCL], ?_,
         by unfold CompPowHeapP; framecalc using hmC1⟩⟩
      rw [hi1, list_take_set_prefix (by omega), htkC, List.take_succ_eq_append_getElem (by omega)]
    · rw [hdNat] at higeC; have hiEqC : i.toNat = d := by omega
      rw [hiEqC, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htkC
      let CMe := qMatPow CM e.toNat; have hde := qMatPow_dims CM hCMsq e.toNat
      have hCMeRows : CMe.rows = d := by rw [hde.1, hCMrows]
      have hCMeSq : CMe.rows = CMe.cols := by rw [hde.1, hde.2]
      fwhile_vars (μ := fun _ k => d + 1 - k.toNat)
        (inv := fun okK k mK =>
          ∃ (stK : PoolState) (psK curK : List (BitVec 64)) (psZK curZK : FmpzPoly),
            stK.Wf ∧ st.Extends stK ∧ st1.Extends stK ∧ stL.Extends stK ∧
            1 ≤ k.toNat ∧ k.toNat ≤ d + 1 ∧ (okK = 0#64 ∨ okK = 1#64) ∧
            psK.length = d + 1 ∧ curK.length = d ∧
            (okK = 1#64 → psZK.length = k.toNat ∧ curZK.length = d ∧
              BigIntListDenotes stK (psK.take k.toNat) psZK ∧ BigIntListDenotes stK curK curZK ∧
              (∀ r, r < k.toNat → (psZK.getD r 0 : Rat) = qMatTrace (qMatPow CMe r)) ∧
              (k.toNat ≤ d → ∀ i j, i < d → j < d →
                (evalMatPoly CM curZK d).get i j = (qMatPow CMe k.toNat).get i j)) ∧
            CompPowHeapP ctx pool arena paP psP accP pwrP curP stK ar arF
              paWs1 psK accL pwrL curK PRzPre PM R mK)
      · rintro ⟨stK, psK, curK, psZK, curZK, hwfK, hExt0K, hExt1K, hExtLK,
          hk1, hkLe, hokK01, hpsKL, hcurKL, hinvK, hmK⟩
        have hBackK := hBack; refine wp_join_state0 (α := Unit)
          (Inv := fun _ m' => m' = mK ∧ (d < k.toNat ∨ okK = 0#64)) ?_ ?_
        · rintro _ _ m' ⟨hm', hDoneK⟩; subst m'
          fjoin_vars (inv := fun okF mF =>
            storeOk mF i64 (arena + 8#64) ∧
            Q (okF, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
          · intro hEnd; exact hAfter okF i mF hEnd
          · fbranch hokKNz2 hokK0
            · have hokK1 : okK = 1#64 := hokK01.resolve_left hokKNz2
              have hkEnd : k.toNat = d + 1 := hDoneK.elim (Nat.le_antisymm hkLe) fun h0 =>
                absurd (hokK1.symm.trans h0) (by decide)
              obtain ⟨hpsZKL, _, hdPsK, _, hpsTr, _⟩ := hinvK hokK1
              rw [hkEnd] at hpsZKL hdPsK hpsTr ; have hctxK := flintPolyCtxPtrs_unpack hmK
              refine wp_call_spec hPsToPolyR ?_; dsimp only [vals, Arg.val]
              refine ⟨rfl, stK, psK, psZK, _, hwfK,
                by rw [hdNat]; exact Nat.le_trans (by decide : 1 ≤ 2) hdGe2,
                by rw [hdNat, hpsKL]; exact Nat.le_refl _, by rw [hpsKL]; exact hd1_58,
                by rw [hdNat]; exact hpsZKL, by rw [hdNat]; exact hdPsK,
                by framecalc using hctxK, ?_⟩
              dsimp only; intro rcF stF mF hrcF hwfF hExtKF
              have hExt0F := PoolState.Extends.trans hExt0K hExtKF ; constructor
              · intro _ Rz hRzLen hRzLead hRzRec hmF1
                rw [hdNat] at hRzLen hRzLead hRzRec
                have hmFM1 := sep_mono (P' := PM stF) (fun _ => hPMm hExtKF)
                  (by framecalc using hmF1 : (PM stK ⋆ _) mF)
                have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stF) (ar := arF) (m := mF) (by framecalc using hmFM1)
                obtain ⟨hstTop, hmOut⟩ := comp_pow_release_ptrs (d := d) (mE := mF)
                  (Nat.lt_of_succ_lt hd1_58) hInvF hpaLen1 hpsKL haccLL hpwrLL hcurKL
                  (by framecalc using hctxF)
                exact hJ 1#64 mF ⟨hstTop, (hQ 1#64 stF _ (Or.inr rfl) hwfF hExt0F).1 rfl Rz
                  hePos (by rw [hRzLen, hd]; exact Nat.sub_add_cancel (Nat.le_of_succ_le hM2))
                  (comp_rz_lead_of_len hRzLen hRzLead)
                  (comp_pow_ps_to_poly_cp hd (Nat.le_trans (by decide : 1 ≤ 2) hdGe2)
                    hRzLen hRzLead hpsTr hRzRec) (by framecalc using hmOut)⟩
              · intro _ hmF0
                have hmFM0 := sep_mono (P' := PM stF) (fun _ => hPMm hExtKF)
                  (by framecalc using hmF0 : (PM stK ⋆ _) mF)
                have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stF) (ar := arF) (m := mF) (by framecalc using hmFM0)
                exact hJ 0#64 mF (hExitFail stF psK curK mF hwfF hExt0F hpsKL hcurKL
                  (by unfold CompPowHeapP; framecalc using hctxF))
            · exact hJ okK mK (by
                rw [hokK0]; exact hExitFail stK psK curK mK hwfK hExt0K hpsKL hcurKL hmK)
        · intro J0 hJ0; fbranch hkLeD hkGtD
          · rw [hdNat] at hkLeD; fbranch hokKNz hokK0
            · have hokK1 : okK = 1#64 := hokK01.resolve_left hokKNz
              obtain ⟨hpsZKL, hcurZKL, hdPsK, hdCurK, hpsTr, hEvCur⟩ := hinvK hokK1
              have hEvCurK := hEvCur hkLeD
              let skVal := intSum (fun r => curZK.getD r 0 * paZs.getD r 0) d
              have hskTr : (skVal : Rat) = qMatTrace (qMatPow CMe k.toNat) :=
                comp_pow_sk_trace hd hpaTraces hEvCurK
              fjoin_vars (inv := fun okB sB jDummy mB =>
                ∃ stB : PoolState,
                  stB.Wf ∧ st.Extends stB ∧ st1.Extends stB ∧ stL.Extends stB ∧ stK.Extends stB ∧
                  (okB = 0#64 ∨ okB = 1#64) ∧ (okB = 1#64 → BigInt.Denotes stB sB skVal) ∧
                  CompPowHeapP ctx pool arena paP psP accP pwrP curP stB ar arF
                    paWs1 psK accL pwrL curK PRzPre PM R mB)
              · rintro ⟨stB, hwfB, hExt0B, hExt1B, hExtLB, hExtKB, hokB01, hdsB, hmB⟩
                have hkLtPs : k.toNat < psK.length := by rw [hpsKL]; exact Nat.lt_succ_of_le hkLeD
                obtain ⟨hsPsK, hmPsK⟩ := array64_store_idx (i := k) (v := sB) hkLtPs
                  (by unfold CompPowHeapP at hmB; framecalc using hmB : (array64 psP psK ⋆ _) mB)
                have hk1Nat := comp_bv64_add1 (x := k)
                  (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_right hkLeD 1) hd1_58)
                    (by decide))
                wp_unfold; refine ⟨hsPsK, ?_⟩
                fjoin_vars (inv := fun okN mN =>
                  ∃ (stN : PoolState) (curN : List (BitVec 64)) (psZN curZN : FmpzPoly),
                    stN.Wf ∧ st.Extends stN ∧ st1.Extends stN ∧ stL.Extends stN ∧
                    (okN = 0#64 ∨ okN = 1#64) ∧ curN.length = d ∧
                    (okN = 1#64 → psZN.length = k.toNat + 1 ∧ curZN.length = d ∧
                      BigIntListDenotes stN ((psK.set k.toNat sB).take (k.toNat + 1)) psZN ∧
                      BigIntListDenotes stN curN curZN ∧
                      (∀ r, r < k.toNat + 1 → (psZN.getD r 0 : Rat) = qMatTrace (qMatPow CMe r)) ∧
                      (k.toNat + 1 ≤ d → ∀ i j, i < d → j < d →
                        (evalMatPoly CM curZN d).get i j = (qMatPow CMe (k.toNat + 1)).get i j)) ∧
                    CompPowHeapP ctx pool arena paP psP accP pwrP curP stN ar arF
                      paWs1 (psK.set k.toNat sB) accL pwrL curN PRzPre PM R mN)
                · rintro ⟨stN, curN, psZN, curZN, hwfN, hExt0N, hExt1N, hExtLN,
                    hokN01, hcurNL, hinvN, hmN⟩
                  refine hBackK okN (k + 1#64) mN
                    (by rw [hk1Nat]; exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hkLeD)
                          (Nat.lt_succ_self _))
                    ⟨stN, psK.set k.toNat sB, curN, psZN, curZN, hwfN, hExt0N, hExt1N, hExtLN,
                     by rw [hk1Nat]; exact Nat.le_add_left 1 _,
                     by rw [hk1Nat]; exact Nat.add_le_add_right hkLeD 1,
                     hokN01, by simp [hpsKL], hcurNL, ?_, hmN⟩
                  rw [hk1Nat]; exact hinvN
                · fbranch hokBNz hokB0
                  · have hokB1 : okB = 1#64 := hokB01.resolve_left hokBNz; fbranch hkLtD hkGeD
                    · rw [hdNat] at hkLtD
                      refine wp_call_spec hMulModAM ?_; dsimp only [vals, Arg.val]
                      refine ⟨rfl, pool, arena, stB, arF, curZK, accZ, curK, accL, _, rfl, hwfB,
                        hInvF.1, hM2, hmonM.2.2, by rw [← hd]; exact hcurKL,
                        by rw [← hd]; exact haccLL, by rw [← hd]; exact hcurZKL,
                        by rw [← hd]; exact haccZL, BigIntListDenotes.mono hExtKB hdCurK,
                        BigIntListDenotes.mono hExtLB hdAccL, by framecalc using hmPsK, ?_⟩
                      dsimp only; intro rcM stM curM mM hrcM hwfM hExtBM hcurML
                      rw [← hd] at hcurML ; have hExt0M := PoolState.Extends.trans hExt0B hExtBM
                      have hExt1M := PoolState.Extends.trans hExt1B hExtBM
                      have hExtLM := PoolState.Extends.trans hExtLB hExtBM ; constructor
                      · intro _ curZM Qp hcurZML hdCurM hmulM hmM
                        rw [← hd] at hcurZML ; fbranch hm0 hmNz; · exact absurd hm0 (by decide)
                        · obtain ⟨hL', hD', hT'⟩ := comp_ps_append hkLtPs hpsZKL
                            (BigIntListDenotes.mono (PoolState.Extends.trans hExtKB hExtBM) hdPsK)
                            (BigInt.Denotes.mono hExtBM (hdsB hokB1)) hpsTr hskTr
                          refine hJ okB mM ⟨stM, curM, psZK ++ [skVal], curZM, hwfM, hExt0M,
                            hExt1M, hExtLM, hokB01, hcurML, fun _ => ⟨hL', hcurZML, hD', hdCurM,
                              hT', fun _ => comp_pow_mul_ev hmonM hM2 hd hCMeRows hCMeSq hcurZKL
                                haccZL hcurZML hmulM hEvCurK (fun i l hi hl => by
                                  rw [comp_qMatPow_one hCMeSq (hCMeRows ▸ hi) (hCMeRows ▸ hl)]
                                  exact hEvAcc i l hi hl)⟩,
                            by unfold CompPowHeapP; framecalc using hmM⟩
                      · intro _ hmM; fbranch hm0 hmNz
                        · exact hJ 0#64 mM ⟨stM, curM, psZK, curZK, hwfM, hExt0M, hExt1M, hExtLM,
                            Or.inl rfl, hcurML, fun h => absurd h (by decide),
                            by unfold CompPowHeapP; framecalc using hmM⟩
                        · exact absurd rfl hmNz
                    · rw [hdNat] at hkGeD
                      obtain ⟨hL', hD', hT'⟩ := comp_ps_append hkLtPs hpsZKL
                        (BigIntListDenotes.mono hExtKB hdPsK) (hdsB hokB1) hpsTr hskTr
                      exact hJ okB _ ⟨stB, curK, psZK ++ [skVal], curZK, hwfB, hExt0B, hExt1B,
                        hExtLB, hokB01, hcurKL, fun _ => ⟨hL', hcurZKL, hD',
                          BigIntListDenotes.mono hExtKB hdCurK, hT',
                          fun hle => absurd hle (Nat.not_le_of_lt (Nat.lt_succ_of_le hkGeD))⟩,
                        by unfold CompPowHeapP; framecalc using hmPsK⟩
                  · exact hJ okB _ ⟨stB, curK, psZK, curZK, hwfB, hExt0B, hExt1B, hExtLB, hokB01,
                      hcurKL, fun h => absurd (hokB0.symm.trans h) (by decide),
                      by unfold CompPowHeapP; framecalc using hmPsK⟩
              · exact comp_pow_dot_wp Γ hMulOom hAddOom (PM := PM) hPMm (Nat.lt_of_succ_lt hd1_58)
                  hdNat hokK1 hwfK hExt0K hExt1K hExtLK hpaLen1 hpaZLen hcurKL hcurZKL hpaDen
                  hdCurK hmK (fun okB sB jB stB mB h1 h2 h3 h4 h5 h6 h7 h8 =>
                    hJ okB sB jB mB ⟨stB, h1, h2, h3, h4, h5, h6, h7, h8⟩)
            · exact hJ0 () mK ⟨rfl, Or.inr hokK0⟩
          · rw [hdNat] at hkGtD; exact hJ0 () mK ⟨rfl, Or.inl hkGtD⟩
      · have h1Nat : (1#64 : BitVec 64).toNat = 1 := rfl
        have hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hdGe2
        refine hJ okL 1#64 mC ⟨stL, psWs0.set 0 (paWs1[0]'(by rw [hpaLen1]; exact hd0)), curC,
          [paZs.getD 0 0], accZ, hwfL, hExt0L, hExt1L, PoolState.Extends.refl stL,
          by rw [h1Nat]; exact Nat.le_refl 1,
          by rw [h1Nat]; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_succ_of_le hdGe2),
          Or.inr hok1, by simp [hpsLen0], hcurCL,
          fun _ => ⟨rfl, haccZL, ?_, by rw [htkC]; exact hdAccL, fun r hr => ?_,
            fun _ i j hi hj => by
              rw [h1Nat, comp_qMatPow_one hCMeSq (hCMeRows ▸ hi) (hCMeRows ▸ hj)]
              exact hEvAcc i j hi hj⟩, hmC⟩
        · rw [h1Nat, List.take_succ_eq_append_getElem (by simp [hpsLen0]),
            List.take_zero, List.nil_append, List.getElem_set_self]
          exact ⟨by
            rw [list_getD_lt (by rw [hpaZLen]; exact hd0)] ; exact BigInt.Denotes.mono hExt1L
              (BigIntListDenotes.getElem hpaDen 0 (by rw [hpaLen1]; exact hd0)
                (by rw [hpaZLen]; exact hd0)), trivial⟩
        · rw [h1Nat] at hr ; have hr0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
          subst hr0 ; have h0 := hpaTraces 0 hd0
          simpa [CMe, qMatTrace, qMatPow, qMatOne, hde.1] using h0
  · exact hJ 0#64 _ ⟨curWs0, Nat.zero_le _, hcurLen0, by simp,
      by unfold CompPowHeapP; framecalc using hmPs0⟩

set_option maxHeartbeats 800000 in
/-- Parameterized `FlintPolyCtxPtrs` + `PRz`/`PM` core proof for `fmpz_poly_composed_pow_monic`. -/
theorem fmpz_poly_composed_pow_monic_core_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    {ctx pool arena rz monic e : BitVec 64} {st : PoolState} {ar : ArenaState}
    {M : FmpzPoly} {cap : Nat}
    {PRzPre : Mem 64 → Prop} {PRzPost : PoolState → FmpzPoly → Mem 64 → Prop}
    {PM : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hPMm : ∀ {s1 s2 m'}, s1.Extends s2 → PM s1 m' → PM s2 m')
    (hPMr : ∀ {m' F}, (PM st ⋆ F) m' → FmpzPolyReads st m' monic M)
    (hRzS : ∀ {m' F}, (PRzPre ⋆ F) m' → (FmpzPolySlotCap rz cap ⋆ F) m')
    (hDeg1 : ∀ (c0 : Int) (m0H : BitVec 64), M = [c0, 1] → 1 ≤ e.toNat → 2 ≤ cap →
      BigInt.Denotes st m0H c0 →
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
          (Arg.var pool, Arg.var m0H, ())
        fun p_12 => Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_13 =>
          Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_14 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                        args := (Arg.var p_14.1, Arg.imm 0, ()) } fun p_15 =>
            Expr.jnz (Arg.var p_15.1) (Expr.ret (Arg.imm 0, ()))
              (Expr.load i64 (Arg.var rz) fun ld =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.imm 0, Arg.imm 8, ()) } fun p_16 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ld, Arg.var p_16.1, ()) } fun p_17 =>
               Expr.store (t := i64) (Arg.var p_14.1) (Arg.var p_17.1)
                 (Expr.load i64 (Arg.var rz) fun ld =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.imm 1, Arg.imm 8, ()) } fun p_18 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var ld, Arg.var p_18.1, ()) } fun p_19 =>
                  Expr.store (t := i64) (Arg.imm 3) (Arg.var p_19.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var rz, Arg.imm 8, ()) } fun p =>
                     Expr.store (t := i64) (Arg.imm 2) (Arg.var p.1)
                       (Expr.ret (Arg.imm 1, ())))))) Blocks.nil)
            (fun Js => Expr.let_ {
                sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                args := (Arg.var p_13.1, Arg.imm 0, ()) } fun p =>
              Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg"
                  (Arg.var pool, Arg.var p_13.1, ()) fun p =>
                  Expr.jump Js.1 (Arg.var p.1, ())))) Blocks.nil)
          (fun Js => Expr.let_ {
              sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
              args := (Arg.var p_12.1, Arg.imm 0, ()) } fun p_13 =>
            Expr.jnz (Arg.var p_13.1) (Expr.jump Js.1 (Arg.imm 0, ()))
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
                (Arg.var pool, Arg.var p_12.1, Arg.var e, ()) fun p =>
                Expr.jump Js.1 (Arg.var p.1, ())))) m)
    (hPsNaiveM : Γ.Has "fmpz_poly_power_sums_naive" (fmpzPolyPowerSumsNaivePSpec monic M PM))
    (hMulModAM : Γ.Has "fmpz_poly_mulmod_monic" (fmpzPolyMulmodMonicInplaceAPSpec monic M PM))
    (hBinpow : ∀ {paP psP accP pwrP curP : BitVec 64} {st1 : PoolState} {arF : ArenaState}
      {d : Nat} {paWs1 psWs0 accWs0 pwrWs0 curWs0 : List (BitVec 64)} {accZ0 pwrZ0 : FmpzPoly}
      {m0 : Mem 64} {eAfter : Tup Val [i64, i64] → Expr Val Cont [i64]},
      zPolyIsMonic M → 2 ≤ M.length → d = M.length - 1 → st1.Wf → st.Extends st1 → arF.Wf →
      accWs0.length = d → pwrWs0.length = d → accZ0.length = d → pwrZ0.length = d →
      BigIntListDenotes st1 accWs0 accZ0 → BigIntListDenotes st1 pwrWs0 pwrZ0 →
      (∀ i j, i < d → j < d →
        (evalMatPoly (companionMat (zPolyToQ M)) accZ0 d).get i j =
        (qMatPow (companionMat (zPolyToQ M)) 0).get i j) →
      (∀ i j, i < d → j < d →
        (evalMatPoly (companionMat (zPolyToQ M)) pwrZ0 d).get i j =
        (qMatPow (companionMat (zPolyToQ M)) 1).get i j) →
      CompPowHeapP ctx pool arena paP psP accP pwrP curP st1 ar arF
        paWs1 psWs0 accWs0 pwrWs0 curWs0 PRzPre PM R m0 →
      (∀ okL curE stL accL pwrL accZ mL, stL.Wf → st.Extends stL → st1.Extends stL →
        (okL = 0#64 ∨ okL = 1#64) → (curE = 0#64 ∨ okL = 0#64) → accL.length = d → pwrL.length = d →
        (okL = 1#64 → accZ.length = d ∧ BigIntListDenotes stL accL accZ ∧
          ∀ i j, i < d → j < d →
            (evalMatPoly (companionMat (zPolyToQ M)) accZ d).get i j =
            (qMatPow (companionMat (zPolyToQ M)) e.toNat).get i j) →
        CompPowHeapP ctx pool arena paP psP accP pwrP curP stL ar arF
          paWs1 psWs0 accL pwrL curWs0 PRzPre PM R mL →
        wp Γ Q X (eAfter (okL, curE, ())) mL) →
      wp Γ Q X (Expr.group (sig := [[i64, i64]]) (fun Js_2 => Blocks.cons (fun p_36 =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eAfter p_36) Blocks.nil) fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                      args := (Arg.var p_36.2.1, Arg.imm 0, ()) } fun p_37 =>
          Expr.jnz (Arg.var p_37.1) (Expr.let_ {
              sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
              args := (Arg.var p_36.1, Arg.imm 0, ()) } fun p_38 =>
            Expr.jnz (Arg.var p_38.1) (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p_39 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                          args := (Arg.var p_36.2.1, Arg.imm 1, ()) } fun p_40 =>
              Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                Expr.jump Js_2.1 (Arg.var p.1, Arg.var p_40.1, ())) Blocks.nil) fun Js =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                            args := (Arg.var p_40.1, Arg.imm 0, ()) } fun p_41 =>
                Expr.jnz (Arg.var p_41.1) (Expr.let_ {
                    sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                    args := (Arg.var p_39.1, Arg.imm 0, ()) } fun p_42 =>
                  Expr.jnz (Arg.var p_42.1) (Expr.call (as := [i64, i64, i64, i64, i64])
                      (bs := [i64]) "fmpz_poly_mulmod_monic"
                    (Arg.var ctx, Arg.var pwrP, Arg.var pwrP, Arg.var pwrP, Arg.var monic, ())
                    fun p => Expr.let_ {
                      sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                    Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                      (Expr.jump Js.1 (Arg.var p_39.1, ())))
                  (Expr.jump Js.1 (Arg.var p_39.1, ())))
                  (Expr.jump Js.1 (Arg.var p_39.1, ()))) Blocks.nil) fun Js =>
              Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                          args := (Arg.var p_36.2.1, Arg.imm 1, ()) } fun p_39 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                          args := (Arg.var p_39.1, Arg.imm 0, ()) } fun p_40 =>
              Expr.jnz (Arg.var p_40.1) (Expr.call (as := [i64, i64, i64, i64, i64])
                  (bs := [i64]) "fmpz_poly_mulmod_monic"
                (Arg.var ctx, Arg.var accP, Arg.var accP, Arg.var pwrP, Arg.var monic, ()) fun p =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                            args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                  (Expr.jump Js.1 (Arg.var p_36.1, ())))
              (Expr.jump Js.1 (Arg.var p_36.1, ())))
            (Expr.jump Js.1 ())) (Expr.jump Js.1 ())) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 1, Arg.var e, ()))) m0)
    (hPsToPolyR :
      Γ.Has "fmpz_poly_power_sums_to_poly" (fmpzPolyPowerSumsToPolyPSpec rz PRzPre PRzPost))
    (hwf : st.Wf) (harWf : ar.Wf) (hM2 : 2 ≤ M.length) (hMlead : zPolyLead M = 1)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ PRzPre ⋆ PM st ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rz : FmpzPoly, 1 ≤ e.toNat → Rz.length = M.length → zPolyLead Rz = 1 →
        (Rz.map fun c : Int => (c : Rat)) =
          charpoly (qMatPowSpec (companionMatSpec (M.map fun c : Int => (c : Rat))) e.toNat) →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ PRzPost st' Rz ⋆ PM st' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ PRzPre ⋆ PM st' ⋆ R) m' →
        Q (0#64, ()) m')) :
    Func.wp Γ fmpz_poly_composed_pow_monic.body (ctx, rz, monic, e, ()) m Q X := by
  have hctx := flintPolyCtxPtrs_unpack
    (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨cM0, hsM0, _, hnormM, hlenM0, hMle0, hltM0, hdenM0, hldCM0, hldLM0, _, hallM0⟩ :=
    hPMr (by framecalc using hctx : (PM st ⋆ _) m)
  have hMNat : (BitVec.ofNat 64 M.length).toNat = M.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMne : M ≠ [] := by cases M with | nil => simp at hM2 | cons _ _ => simp
  have hmonM : zPolyIsMonic M := ⟨hnormM, hMne, hMlead⟩; let d := M.length - 1
  have hdBv : BitVec.ofNat 64 M.length - 1 = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hMNat]; change 1 ≤ M.length; omega),
      hMNat, show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hdNat : (BitVec.ofNat 64 d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨cRz, nRz, wsRz, hnRzLe, hwsRzLen, hltRz, hflatRz⟩ := fmpzPolySlotCap_unpack
    (hRzS (by framecalc using hctx : (PRzPre ⋆ _) m))
  have hcapNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hflatRz)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hflatRz)
  have hldCap : loadVal m i64 (rz + 16#64) = some (BitVec.ofNat 64 cap) :=
    loadVal_cell64 (by framecalc using hflatRz)
  dsimp only [Func.wp, fmpz_poly_composed_pow_monic, fmpz_poly_composed_pow_monic_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 M.length, hldLM0, ?_⟩
  fbranch hbadLen hokLen
  · exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  fbranch he0 heNe0
  · exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  · have hePos : 1 ≤ e.toNat := bv64_ne_zero_toNat_pos heNe0
    refine ⟨pool, hldPool, arena, hldAr, BitVec.ofNat 64 M.length, hldLM0,
      BitVec.ofNat 64 cap, hldCap, ?_⟩
    rw [hdBv]; fbranch hcapBad hcapOk
    · exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
    · have hcapGe : d + 1 ≤ cap := by rw [hcapNat, hdNat] at hcapOk; omega
      fbranch hd1 hdGe2
      · have hdEq1 : d = 1 := by have := congrArg BitVec.toNat hd1; rwa [hdNat] at this
        have hMlen2 : M.length = 2 := by omega
        cases hMc : M with
        | nil => simp [hMc] at hMlen2
        | cons c0 tl =>
          cases tl with
          | nil => simp [hMc] at hMlen2
          | cons c1 tl2 =>
            cases tl2 with
            | cons _ _ => simp [hMc] at hMlen2
            | nil =>
              have hc1 : c1 = 1 := by
                have := hMlead; rw [zPolyLead_eq_getD hnormM hMne, hMc] at this; simpa using this
              subst hc1
              have hldM0 : loadVal m i64 (cM0 + 0#64 * 8#64) = some (hsM0[0]'(by omega)) := by
                rw [Ext.bv64_ptr_add_mul8]; exact hallM0 0 (by omega)
              have hdM0 : BigInt.Denotes st (hsM0[0]'(by omega)) c0 := by
                simpa [hMc] using BigIntListDenotes.getElem hdenM0 0 (by omega) (by omega)
              refine ⟨cM0, hldCM0, hsM0[0]'(by omega), hldM0, ?_⟩
              exact hDeg1 c0 (hsM0[0]'(by omega)) hMc hePos (by omega) hdM0
      · have hdGe2N : 2 ≤ d := by
          have : d ≠ 1 := fun h => hdGe2 (BitVec.eq_of_toNat_eq (by rw [hdNat]; exact h))
          omega
        have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
          loadVal_cell64 (by unfold FlintArenaAt at hctx; framecalc using hctx)
        have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
          (by framecalc using hctx : (FlintArenaAt arena ar ⋆ _) m)
        have h0Inv := compArenaFrameInv_init harWf
        let BaseR : Mem 64 → Prop := MemDom ar.retired ⋆ cell64 ctx pool ⋆
          cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ PRzPre ⋆ PM st ⋆ R
        have hmFrm0 : (FlintArenaAt arena ar.clearRetired ⋆ (MemDom (fun _ => False) ⋆ BaseR)) m :=
          by rw [memDom_empty]; dsimp only [BaseR]; framecalc using hmFrm
        refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨ar.clearRetired, MemDom (fun _ => False) ⋆ BaseR, h0Inv.1, hmFrm0, ?_⟩
        dsimp only; intro paP ma1 hR1; obtain ⟨hI1, hmA1⟩ := comp_arena_alloc_track h0Inv hR1
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, _, hI1.1, hmA1, ?_⟩
        dsimp only; intro psP ma2 hR2; obtain ⟨hI2, hmA2⟩ := comp_arena_alloc_track hI1 hR2
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, _, hI2.1, hmA2, ?_⟩
        dsimp only; intro accP ma3 hR3; obtain ⟨hI3, hmA3⟩ := comp_arena_alloc_track hI2 hR3
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, _, hI3.1, hmA3, ?_⟩
        dsimp only; intro pwrP ma4 hR4; obtain ⟨hI4, hmA4⟩ := comp_arena_alloc_track hI3 hR4
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, _, hI4.1, hmA4, ?_⟩
        dsimp only; intro curP ma5 hR5; obtain ⟨hI5, hmA5⟩ := comp_arena_alloc_track hI4 hR5
        have hRelNull : storeOk ma5 i64 (arena + 8#64) ∧
            Q (0#64, ()) (storeMem ma5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
          obtain ⟨hstTop, mFail⟩ := comp_arena_release_of_inv (arenaPtr := arena) (m := ma5) hI5
            (by dsimp only [BaseR] at hmA5; framecalc using hmA5)
          have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
            (arenaPtr := arena) (st := st) (ar := ar)
            (m := storeMem ma5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
            (by framecalc using mFail)
          exact ⟨hstTop, (hQ 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
            rfl (by framecalc using hctxF)⟩
        fjoin_vars (inv := fun ok mE =>
          storeOk mE i64 (arena + 8#64) ∧
          Q (ok, ()) (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
        · rintro ⟨hstTop, hQEnd⟩; wp_unfold; exact ⟨hstTop, hQEnd⟩
        · have hJExit := hJ; fbranch hpaNe hpa0; rotate_left; · exact hJExit 0#64 ma5 hRelNull
          fbranch hpsNe hps0; rotate_left; · exact hJExit 0#64 ma5 hRelNull
          fbranch haccNe hacc0; rotate_left; · exact hJExit 0#64 ma5 hRelNull
          fbranch hpwrNe hpwr0; rotate_left; · exact hJExit 0#64 ma5 hRelNull
          fbranch hcurNe hcur0; rotate_left; · exact hJExit 0#64 ma5 hRelNull
          let arF := ar.clearRetired.bump (8 * d) |>.bump (8 * (d + 1)) |>.bump (8 * d)
            |>.bump (8 * d) |>.bump (8 * d)
          have hpaEq : paP = _ := (hR1.resolve_left fun h => hpaNe h.1).1
          have hpsEq : psP = _ := (hR2.resolve_left fun h => hpsNe h.1).1
          have haccEq : accP = _ := (hR3.resolve_left fun h => haccNe h.1).1
          have hpwrEq : pwrP = _ := (hR4.resolve_left fun h => hpwrNe h.1).1
          have hcurEq : curP = _ := (hR5.resolve_left fun h => hcurNe h.1).1
          have hszD := comp_sz_8n (by omega : 1 ≤ d) (by omega)
          have hszD1 := comp_sz_8n1 (n := d) (by omega)
          simp only [show paP ≠ 0#64 from hpaNe, show psP ≠ 0#64 from hpsNe,
            show accP ≠ 0#64 from haccNe, show pwrP ≠ 0#64 from hpwrNe,
            show curP ≠ 0#64 from hcurNe, hszD, hszD1, ↓reduceIte]
            at hI5 hmA5 hpsEq haccEq hpwrEq hcurEq
          have hInvF : CompArenaFrameInv ar arF
              (fun k => inRange paP (8 * d) k ∨ inRange psP (8 * (d + 1)) k ∨
                inRange accP (8 * d) k ∨ inRange pwrP (8 * d) k ∨ inRange curP (8 * d) k) :=
            ⟨hI5.1, hI5.2.1, hI5.2.2.1, hI5.2.2.2.1, hI5.2.2.2.2.1,
              fun k => by have := hI5.2.2.2.2.2 k; grind⟩
          have hm5Raw : (FlintArenaAt arena arF ⋆ region paP (8 * d) ⋆ region psP (8 * (d + 1)) ⋆
              region accP (8 * d) ⋆ region pwrP (8 * d) ⋆ region curP (8 * d) ⋆
              BaseR) ma5 := by
            have hcov5 := hI5.2.2.2.2.2; have htopCap := hInvF.1.1; have hcap58 := hInvF.1.2.1
            have hfit : arF.top - ar.top ≤ 2 ^ 64 := by omega
            rw [memDom_congr hcov5, ← region_eq_memDom hfit] at hmA5
            have hsum : arF.top - ar.top = 8 * d + (8 * (d + 1) + (8 * d + (8 * d + 8 * d))) := by
              dsimp only [arF, ArenaState.bump, ArenaState.clearRetired]; omega
            rw [hsum] at hmA5; repeat rw [region_split (by omega)] at hmA5
            have hptrs : paP = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
                psP = paP + BitVec.ofNat 64 (8 * d) ∧ accP = psP + BitVec.ofNat 64 (8 * (d + 1)) ∧
                pwrP = accP + BitVec.ofNat 64 (8 * d) ∧ curP = pwrP + BitVec.ofNat 64 (8 * d) :=
              ⟨by simpa [ArenaState.clearRetired] using hpaEq,
               by rw [hpsEq, hpaEq]; simp [ArenaState.bump, ArenaState.clearRetired,
                    BitVec.add_assoc, BitVec.ofNat_add],
               by rw [haccEq, hpsEq]; simp [ArenaState.bump, ArenaState.clearRetired,
                    BitVec.add_assoc, BitVec.ofNat_add],
               by rw [hpwrEq, haccEq]; simp [ArenaState.bump, ArenaState.clearRetired,
                    BitVec.add_assoc, BitVec.ofNat_add],
               by rw [hcurEq, hpwrEq]; simp [ArenaState.bump, ArenaState.clearRetired,
                    BitVec.add_assoc, BitVec.ofNat_add]⟩
            rw [← hptrs.1, ← hptrs.2.1, ← hptrs.2.2.1, ← hptrs.2.2.2.1, ← hptrs.2.2.2.2] at hmA5
            framecalc using hmA5
          obtain ⟨paWs0, hpaLen0, hm5a⟩ := region_to_array64_sep (n := d) (by omega)
            (by framecalc using hm5Raw : (region paP (8 * d) ⋆ _) ma5)
          obtain ⟨psWs0, hpsLen0, hm5b⟩ := region_to_array64_sep (n := d + 1) (by omega)
            (by framecalc using hm5a : (region psP (8 * (d + 1)) ⋆ _) ma5)
          obtain ⟨accWs0, haccLen0, hm5c⟩ := region_to_array64_sep (n := d) (by omega)
            (by framecalc using hm5b : (region accP (8 * d) ⋆ _) ma5)
          obtain ⟨pwrWs0, hpwrLen0, hm5d⟩ := region_to_array64_sep (n := d) (by omega)
            (by framecalc using hm5c : (region pwrP (8 * d) ⋆ _) ma5)
          obtain ⟨curWs0, hcurLen0, hm5e⟩ := region_to_array64_sep (n := d) (by omega)
            (by framecalc using hm5d : (region curP (8 * d) ⋆ _) ma5)
          have hm5 : CompPowHeapP ctx pool arena paP psP accP pwrP curP st ar arF
              paWs0 psWs0 accWs0 pwrWs0 curWs0 PRzPre PM R ma5 := by
            have hctx5 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
              (arenaPtr := arena) (st := st) (ar := arF) (by framecalc using hm5e :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                  FlintArenaAt arena arF ⋆ _) ma5)
            unfold CompPowHeapP; framecalc using hctx5
          let CM := companionMat (zPolyToQ M); have hCMsq : CM.rows = CM.cols := rfl
          have hCMrows : CM.rows = d := by
            dsimp [CM, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [List.length_map]
          have hExitFail : ∀ (stE : PoolState) (paE psE accE pwrE curE : List (BitVec 64))
              (mE : Mem 64), stE.Wf → st.Extends stE → paE.length = d → psE.length = d + 1 →
              accE.length = d → pwrE.length = d → curE.length = d →
              CompPowHeapP ctx pool arena paP psP accP pwrP curP stE ar arF
                paE psE accE pwrE curE PRzPre PM R mE →
              storeOk mE i64 (arena + 8#64) ∧
              Q (0#64, ()) (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
            intro stE paE psE accE pwrE curE mE hwfE hExtE hl1 hl2 hl3 hl4 hl5 hmE
            obtain ⟨hstTop, hmOut⟩ := comp_pow_release_ptrs (d := d) (mE := mE) (by omega) hInvF
              hl1 hl2 hl3 hl4 hl5 (by unfold CompPowHeapP at hmE; framecalc using hmE)
            exact ⟨hstTop, (hQ 0#64 stE _ (Or.inl rfl) hwfE hExtE).2 rfl (by framecalc using hmOut)⟩
          have hdm1 : (BitVec.ofNat 64 d - 1).toNat = d - 1 := by
            rw [show (1 : BitVec 64) = 1#64 from rfl, comp_bv64_sub1 (by rw [hdNat]; omega), hdNat]
          refine wp_call_spec hPsNaiveM ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨rfl, st, paWs0, _, hwf, by rw [hdm1, hpaLen0]; omega, by omega,
            by have h := flintPolyCtxPtrs_unpack hm5; framecalc using h, ?_⟩
          dsimp only; intro rcPs st1 paWs1 mPs hrcPs hwf1 hExt1 hpaLen1
          rw [hpaLen0] at hpaLen1; constructor
          · intro _ _ paZs hpaZLen hpaDen hpaVals hmPsRaw
            fbranch hpsOk hpsFail; rotate_left; · exact absurd hpsFail (by decide)
            rw [hdm1] at hpaZLen hpaDen hpaVals
            rw [show d - 1 + 1 = d by omega] at hpaZLen hpaDen
            rw [List.take_of_length_le (by omega)] at hpaDen
            have hmPs : CompPowHeapP ctx pool arena paP psP accP pwrP curP st1 ar arF
                paWs1 psWs0 accWs0 pwrWs0 curWs0 PRzPre PM R mPs := by
              have h := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
                (st := st1) (ar := arF) (m := mPs) (by framecalc using hmPsRaw)
              unfold CompPowHeapP; framecalc using h
            have hpaTraces : ∀ j, j < d → (paZs.getD j 0 : Rat) = qMatTrace (qMatPow CM j) := by
              intro j hj; rw [hpaVals j (by omega), zPolyPowerSumSpec_eq]
              exact zPolyPowerSum_eq_companionTrace hmonM hM2 j
            fwhile_vars (μ := fun i => d - i.toNat) (inv := fun i m1 =>
                ∃ accWs pwrWs : List (BitVec 64),
                  i.toNat ≤ d ∧ accWs.length = d ∧ pwrWs.length = d ∧
                  (∀ k, k < i.toNat → accWs.getD k 0#64 = 1#64 ∧ pwrWs.getD k 0#64 = 1#64) ∧
                  CompPowHeapP ctx pool arena paP psP accP pwrP curP st1 ar arF
                    paWs1 psWs0 accWs pwrWs curWs0 PRzPre PM R m1)
            · rintro ⟨accWs, pwrWs, hile, haccL, hpwrL, hallZ, hm1⟩; fbranch hilt hige
              · rw [hdNat] at hilt
                obtain ⟨hs1, hm2⟩ := array64_store_idx (i := i) (v := 1#64)
                  (by rw [haccL]; exact hilt)
                  (by unfold CompPowHeapP at hm1; framecalc using hm1 : (array64 accP accWs ⋆ _) m1)
                obtain ⟨hs2, hm3⟩ := array64_store_idx (m := storeMem m1 i64 (accP + i * 8#64) 1#64)
                  (i := i) (v := 1#64) (by rw [hpwrL]; exact hilt)
                  (by framecalc using hm2 : (array64 pwrP pwrWs ⋆ _) _)
                have hi1 := comp_bv64_add1 (x := i)
                  (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hilt)
                    (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.lt_of_le_of_lt hMle0 hltM0)))
                    (by decide))
                wp_unfold; refine ⟨hs1, hs2,
                  hBack (i + 1#64) _
                    (by rw [hi1]; exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
                  ⟨accWs.set i.toNat 1#64, pwrWs.set i.toNat 1#64,
                   by rw [hi1]; exact Nat.succ_le_of_lt hilt, by simp [haccL], by simp [hpwrL], ?_,
                   by unfold CompPowHeapP; framecalc using hm3⟩⟩
                intro k hk; rw [hi1] at hk
                have hkD : k < d := Nat.lt_of_lt_of_le hk (Nat.succ_le_of_lt hilt)
                rw [list_getD_lt (by simp [haccL]; exact hkD),
                  list_getD_lt (by simp [hpwrL]; exact hkD)]
                by_cases hke : k = i.toNat; · subst hke; simp
                · have hkLt : k < i.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hke
                  rw [List.getElem_set_ne (Ne.symm hke), List.getElem_set_ne (Ne.symm hke),
                    ← list_getD_lt (by rw [haccL]; exact hkD),
                    ← list_getD_lt (by rw [hpwrL]; exact hkD)]
                  exact hallZ k hkLt
              · rw [hdNat] at hige; have hiEq : i.toNat = d := Nat.le_antisymm hile hige
                obtain ⟨hsA, hm2⟩ := array64_store_idx (i := 0#64) (v := 3#64)
                  (by change 0 < accWs.length; rw [haccL]
                      exact Nat.lt_of_lt_of_le (by decide) hdGe2N)
                  (by unfold CompPowHeapP at hm1; framecalc using hm1 : (array64 accP accWs ⋆ _) m1)
                obtain ⟨hsP, hm3⟩ := array64_store_idx
                  (m := storeMem m1 i64 (accP + 0#64 * 8#64) 3#64) (i := 1#64) (v := 3#64)
                  (by change 1 < pwrWs.length; rw [hpwrL]; exact hdGe2N)
                  (by framecalc using hm2 : (array64 pwrP pwrWs ⋆ _) _)
                obtain ⟨haccDen0, hpwrDen0⟩ := comp_pow_init_denotes hdGe2N haccL hpwrL
                  (fun k hk => hallZ k (hiEq ▸ hk))
                wp_unfold; refine ⟨hsA, hsP, ?_⟩
                refine hBinpow
                  (accWs0 := accWs.set 0 3#64) (pwrWs0 := pwrWs.set 1 3#64)
                  (accZ0 := 1 :: List.replicate (d - 1) 0)
                  (pwrZ0 := 0 :: 1 :: List.replicate (d - 2) 0)
                  hmonM hM2 rfl hwf1 hExt1 hInvF.1
                  (by rw [List.length_set]; exact haccL) (by rw [List.length_set]; exact hpwrL)
                  (by simp; exact Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hdGe2N))
                  (by simp; exact Nat.sub_add_cancel hdGe2N)
                  haccDen0 hpwrDen0
                  (evalMatPoly_one hCMrows hCMsq (Nat.lt_of_lt_of_le (by decide : 0 < 2) hdGe2N))
                  (evalMatPoly_x hCMrows hCMsq hdGe2N)
                  (by unfold CompPowHeapP; framecalc using hm3) ?_
                intro okL curE stL accL pwrL accZ mL hwfL hExt0L hExt1L hokL01 _ haccLL hpwrLL
                  hinvOkL hmL
                fjoin_vars (inv := fun okEnd iDummy mEnd =>
                  storeOk mEnd i64 (arena + 8#64) ∧
                  Q (okEnd, ()) (storeMem mEnd i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
                · intro hEnd; exact hJExit okEnd mEnd hEnd
                · have hJAfter := hJ; fbranch hokNz hok0
                  · have hok1 : okL = 1#64 := hokL01.resolve_left hokNz
                    obtain ⟨haccZL, hdAccL, hEvAcc⟩ := hinvOkL hok1
                    exact comp_pow_traces_wp Γ hMulOom hAddOom (PM := PM) hPMm hMulModAM hPsToPolyR
                      hmonM hM2 rfl
                      hdGe2N
                      (by rw [show d + 1 = M.length from Nat.sub_add_cancel (Nat.le_of_succ_le hM2)]
                          exact Nat.lt_of_le_of_lt hMle0 hltM0)
                      hdNat hePos hok1 hwfL hExt0L hExt1L hpaLen1 hpsLen0 haccLL
                      hpwrLL hcurLen0 hpaZLen haccZL hpaDen hdAccL hpaTraces hEvAcc hInvF hmL hQ
                      (fun okF iEnd mEnd h => hJAfter okF iEnd mEnd h)
                  · exact hJAfter okL i mL (by
                      rw [hok0]
                      exact hExitFail stL paWs1 psWs0 accL pwrL curWs0 mL hwfL hExt0L
                        hpaLen1 hpsLen0 haccLL hpwrLL hcurLen0 hmL)
            · exact hJ 0#64 mPs ⟨accWs0, pwrWs0, Nat.zero_le _, haccLen0, hpwrLen0,
                fun _ h => absurd h (Nat.not_lt_zero _), hmPs⟩
          · intro _ hmPs; fbranch hpsOk hpsFail; · exact absurd rfl hpsOk
            · have hctxPs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := st1) (ar := arF) (m := mPs) (by framecalc using hmPs)
              exact hJExit 0#64 mPs (hExitFail st1 paWs1 psWs0 accWs0 pwrWs0 curWs0 mPs hwf1 hExt1
                hpaLen1 hpsLen0 haccLen0 hpwrLen0 hcurLen0
                (by unfold CompPowHeapP; framecalc using hctxPs))

/-- `fmpz_poly_composed_pow_monic(ctx, rz, monic, e) -> {0, 1}`: exact monic integer polynomial
matching `charpoly (C_monic ^ e)`, reclaiming all scratch (`ar' = ar`). -/
theorem fmpz_poly_composed_pow_monic_wp (Γ : Env)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) (hPow : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPsNaive : Γ.Has "fmpz_poly_power_sums_naive" fmpzPolyPowerSumsNaiveSpec)
    (hMulModA : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicInplaceASpec)
    (hMulModSq : Γ.Has "fmpz_poly_mulmod_monic" fmpzPolyMulmodMonicSqSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hPsToPoly : Γ.Has "fmpz_poly_power_sums_to_poly" fmpzPolyPowerSumsToPolySpec) :
    ∀ xs m Q X, fmpzPolyComposedPowMonicSpec xs m Q X →
      Func.wp Γ fmpz_poly_composed_pow_monic.body xs m Q X := by
  rintro ⟨ctx, rz, monic, e, ⟨⟩⟩ m Q X ⟨st, ar, M, cap, R, hwf, harWf, hM2, hMlead, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hptrs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar) (m := m) (by framecalc using hctx)
  obtain ⟨cRz, nRz, wsRz, hnRzLe, hwsRzLen, hltRz, hflatRz⟩ := fmpzPolySlotCap_unpack
    (by framecalc using hctx : (FmpzPolySlotCap rz cap ⋆ _) m)
  refine fmpz_poly_composed_pow_monic_core_wp Γ hAlloc hMulOom hAddOom
    (PRzPre := FmpzPolySlotCap rz cap) (PRzPost := fun s Rz => FmpzPolyAtCap s rz Rz cap)
    (PM := fun s => FmpzPolyAt s monic M)
    (fun hE h => FmpzPolyAt.mono hE h) (fun h => fmpzPolyAt_reads h) (fun h => h)
    (fun c0 m0H hMc hePos hcap2 hdM0 =>
      comp_pow_deg1_wp Γ hNegOom hPow (ctx := ctx) (rz := rz) (monic := monic) (pool := pool)
        (arena := arena) (cRz := cRz) (ar := ar) (R := R) hwf hePos hnRzLe hwsRzLen hcap2 hltRz
        hdM0 (by rw [hMc] at hflatRz; framecalc using hflatRz) (by rw [hMc] at hQ; exact hQ))
    (fun xs m0 P0 E0 ⟨heq, s0, psWs, F, h0, h1, h2, hm0, hP⟩ =>
      hPsNaive xs m0 P0 E0 ⟨s0, M, psWs, F, h0, h1, h2, heq ▸ hm0, fun rc s1 ps1 m1 hr hw he hl =>
        ⟨fun h1' hM psZ hL hD hV hm1 =>
           (hP rc s1 ps1 m1 hr hw he hl).1 h1' hM psZ hL hD hV (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 ps1 m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun xs m0 P0 E0 ⟨heq, p0, a0, s0, ar0, A0, B0, aH, bH, F, h0, h1, h2, h3, h4, h5, h6, h7, h8,
        h9, h10, hm0, hP⟩ =>
      hMulModA xs m0 P0 E0 ⟨p0, a0, s0, ar0, M, A0, B0, aH, bH, F, h0, h1, h2, h3, h4, h5, h6,
        h7, h8, h9, h10, heq ▸ hm0, fun rc s1 aH' m1 hr hw he hl =>
        ⟨fun h1' Res Qp hL hD hEq hm1 =>
           (hP rc s1 aH' m1 hr hw he hl).1 h1' Res Qp hL hD hEq (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 aH' m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hm0 hA =>
      comp_pow_binpow_wp Γ hMulModA hMulModSq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hm0 hA)
    (fun xs m0 P0 E0 ⟨heq, s0, psHs, psZs, F, h0, h1, h2, h3, h4, h5, hm0, hP⟩ =>
      hPsToPoly xs m0 P0 E0 ⟨s0, psHs, psZs, cap, F, h0, h1, h2, h3, h4, h5, heq ▸ hm0,
        fun rc s1 m1 hr hw he =>
        ⟨fun h1' Out hL hD hR hm1 => (hP rc s1 m1 hr hw he).1 h1' Out hL hD hR (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 m1 hr hw he).2 h0' (heq ▸ hm1)⟩⟩)
    hwf harWf hM2 hMlead (by framecalc using hptrs)
    (fun rc st' m' hrc hwf' hExt => ⟨fun h1 Rz he hL hLd hCp hm' => ?_, fun h0 hm' => ?_⟩)
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ _) m')
    exact (hQ rc st' m' hrc hwf' hExt).1 h1 Rz he hL hLd hCp (by framecalc using h1')
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ _) m')
    exact (hQ rc st' m' hrc hwf' hExt).2 h0 (by framecalc using h1')

/-! ## 2. `fmpz_poly_composed_op_monic` (`36`) -/

private abbrev CompOpHeap (ctx pool arena psaP psbP pscP : BitVec 64)
    (st : PoolState) (ar arF : ArenaState) (psaWs psbWs pscWs : List (BitVec 64))
    (binPred : Mem 64 → Prop) (Extra : PoolState → Mem 64 → Prop) : Mem 64 → Prop :=
  FlintPolyCtxPtrs ctx pool arena st arF ⋆ (array64 psaP psaWs ⋆ array64 psbP psbWs ⋆
  array64 pscP pscWs ⋆ binPred ⋆ MemDom ar.retired ⋆ Extra st)

private theorem comp_op_unpack_4allocs {ctx pool arena psaP psbP pscP binP : BitVec 64}
    {st : PoolState} {ar : ArenaState} {mnN : Nat} {Extra : PoolState → Mem 64 → Prop}
    {d4 : BitVec 64 → Prop} {m4 : Mem 64}
    (hmn58 : mnN < 2 ^ 58)
    (hInv4 : CompArenaFrameInv ar
      (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
        |>.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))) d4)
    (hpaEq : psaP = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top)
    (hpbEq : psbP = (ar.clearRetired.bump (8 * (mnN + 1))).bufPtr +
      BitVec.ofNat 64 (ar.clearRetired.bump (8 * (mnN + 1))).top)
    (hpcEq : pscP = (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))).bufPtr +
      BitVec.ofNat 64 (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))).top)
    (hbnEq : binP = (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
      |>.bump (8 * (mnN + 1))).bufPtr + BitVec.ofNat 64 (ar.clearRetired.bump (8 * (mnN + 1))
      |>.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))).top)
    (hd4 : ∀ k, d4 k ↔ inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
      inRange pscP (8 * (mnN + 1)) k ∨ inRange binP (8 * (mnN + 1)) k)
    (hmA4 : (FlintArenaAt arena (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
      |>.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))) ⋆
      (MemDom d4 ⋆ (MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        BiPool.At pool st ⋆ Extra st))) m4) :
    let arF := ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
      |>.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
    ∃ psa0 psb0 psc0 bin0 : List (BitVec 64),
      psa0.length = mnN + 1 ∧ psb0.length = mnN + 1 ∧ psc0.length = mnN + 1 ∧
      bin0.length = mnN + 1 ∧
      CompArenaFrameInv ar arF
        (fun k => inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
          inRange pscP (8 * (mnN + 1)) k ∨ inRange binP (8 * (mnN + 1)) k) ∧
      CompOpHeap ctx pool arena psaP psbP pscP st ar arF psa0 psb0 psc0
        (array64 binP bin0) Extra m4 := by
  let arF := ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
    |>.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
  have hInvF : CompArenaFrameInv ar arF
      (fun k => inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
        inRange pscP (8 * (mnN + 1)) k ∨ inRange binP (8 * (mnN + 1)) k) := by
    obtain ⟨hwfF, hbufF, hcapF, htopF, hretF, hcovF⟩ := hInv4
    exact ⟨hwfF, hbufF, hcapF, htopF, hretF, fun k => (hd4 k).symm.trans (hcovF k)⟩
  have hm4Raw : (FlintArenaAt arena arF ⋆ region psaP (8 * (mnN + 1)) ⋆
      region psbP (8 * (mnN + 1)) ⋆ region pscP (8 * (mnN + 1)) ⋆
      region binP (8 * (mnN + 1)) ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      Extra st) m4 := by
    have hcov4 := hInv4.2.2.2.2.2; have htopCap : arF.top ≤ arF.cap := hInvF.1.1
    have hcap58 : arF.cap < 2 ^ 58 := hInvF.1.2.1
    have hfit : arF.top - ar.top ≤ 2 ^ 64 := by omega
    rw [memDom_congr hcov4, ← region_eq_memDom hfit] at hmA4
    have hsum : arF.top - ar.top =
        8 * (mnN + 1) + (8 * (mnN + 1) + (8 * (mnN + 1) + 8 * (mnN + 1))) := by
      dsimp only [arF, ArenaState.bump, ArenaState.clearRetired]; omega
    rw [hsum] at hmA4; repeat rw [region_split (by omega)] at hmA4
    have hptrs : psaP = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
        psbP = psaP + BitVec.ofNat 64 (8 * (mnN + 1)) ∧
        pscP = psbP + BitVec.ofNat 64 (8 * (mnN + 1)) ∧
        binP = pscP + BitVec.ofNat 64 (8 * (mnN + 1)) := by
      refine ⟨by simpa [ArenaState.clearRetired] using hpaEq,
        by rw [hpbEq, hpaEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add],
        by rw [hpcEq, hpbEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add],
        by rw [hbnEq, hpcEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add]⟩
    rw [← hptrs.1, ← hptrs.2.1, ← hptrs.2.2.1, ← hptrs.2.2.2] at hmA4; framecalc using hmA4
  obtain ⟨psa0, hpsaL, hm4a⟩ := region_to_array64_sep (n := mnN + 1) (by omega)
    (by framecalc using hm4Raw : (region psaP (8 * (mnN + 1)) ⋆ _) m4)
  obtain ⟨psb0, hpsbL, hm4b⟩ := region_to_array64_sep (n := mnN + 1) (by omega)
    (by framecalc using hm4a : (region psbP (8 * (mnN + 1)) ⋆ _) m4)
  obtain ⟨psc0, hpscL, hm4c⟩ := region_to_array64_sep (n := mnN + 1) (by omega)
    (by framecalc using hm4b : (region pscP (8 * (mnN + 1)) ⋆ _) m4)
  obtain ⟨bin0, hbinL, hm4d⟩ := region_to_array64_sep (n := mnN + 1) (by omega)
    (by framecalc using hm4c : (region binP (8 * (mnN + 1)) ⋆ _) m4)
  have hctx4 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := arF) (by framecalc using hm4d : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena arF ⋆ _) m4)
  exact ⟨psa0, psb0, psc0, bin0, hpsaL, hpsbL, hpscL, hbinL, hInvF,
    by unfold CompOpHeap; framecalc using hctx4⟩

private theorem comp_op_unpack_3allocs {ctx pool arena psaP psbP pscP : BitVec 64}
    {st : PoolState} {ar : ArenaState} {mnN : Nat} {Extra : PoolState → Mem 64 → Prop}
    {d3 : BitVec 64 → Prop} {m3 : Mem 64}
    (hmn58 : mnN < 2 ^ 58)
    (hInv3 : CompArenaFrameInv ar
      (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))) d3)
    (hpaEq : psaP = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top)
    (hpbEq : psbP = (ar.clearRetired.bump (8 * (mnN + 1))).bufPtr +
      BitVec.ofNat 64 (ar.clearRetired.bump (8 * (mnN + 1))).top)
    (hpcEq : pscP = (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))).bufPtr +
      BitVec.ofNat 64 (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))).top)
    (hd3 : ∀ k, d3 k ↔ inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
      inRange pscP (8 * (mnN + 1)) k ∨ False)
    (hmA3 : (FlintArenaAt arena (ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
      |>.bump (8 * (mnN + 1))) ⋆
      (MemDom d3 ⋆ (MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        BiPool.At pool st ⋆ Extra st))) m3) :
    let arF := ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
      |>.bump (8 * (mnN + 1))
    ∃ psa0 psb0 psc0 : List (BitVec 64),
      psa0.length = mnN + 1 ∧ psb0.length = mnN + 1 ∧ psc0.length = mnN + 1 ∧
      CompArenaFrameInv ar arF
        (fun k => inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
          inRange pscP (8 * (mnN + 1)) k ∨ False) ∧
      CompOpHeap ctx pool arena psaP psbP pscP st ar arF psa0 psb0 psc0
        emp Extra m3 := by
  let arF := ar.clearRetired.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1)) |>.bump (8 * (mnN + 1))
  have hInvF : CompArenaFrameInv ar arF
      (fun k => inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
        inRange pscP (8 * (mnN + 1)) k ∨ False) := by
    obtain ⟨hwfF, hbufF, hcapF, htopF, hretF, hcovF⟩ := hInv3
    exact ⟨hwfF, hbufF, hcapF, htopF, hretF, fun k => (hd3 k).symm.trans (hcovF k)⟩
  have hm3Raw : (FlintArenaAt arena arF ⋆ region psaP (8 * (mnN + 1)) ⋆
      region psbP (8 * (mnN + 1)) ⋆ region pscP (8 * (mnN + 1)) ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      Extra st) m3 := by
    have hcov3 := hInv3.2.2.2.2.2; have htopCap : arF.top ≤ arF.cap := hInvF.1.1
    have hcap58 : arF.cap < 2 ^ 58 := hInvF.1.2.1
    have hfit : arF.top - ar.top ≤ 2 ^ 64 := by omega
    rw [memDom_congr hcov3, ← region_eq_memDom hfit] at hmA3
    have hsum : arF.top - ar.top = 8 * (mnN + 1) + (8 * (mnN + 1) + 8 * (mnN + 1)) := by
      dsimp only [arF, ArenaState.bump, ArenaState.clearRetired]; omega
    rw [hsum] at hmA3; repeat rw [region_split (by omega)] at hmA3
    have hptrs : psaP = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
        psbP = psaP + BitVec.ofNat 64 (8 * (mnN + 1)) ∧
        pscP = psbP + BitVec.ofNat 64 (8 * (mnN + 1)) := by
      refine ⟨by simpa [ArenaState.clearRetired] using hpaEq,
        by rw [hpbEq, hpaEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add],
        by rw [hpcEq, hpbEq]; simp [ArenaState.bump, ArenaState.clearRetired,
            BitVec.add_assoc, BitVec.ofNat_add]⟩
    rw [← hptrs.1, ← hptrs.2.1, ← hptrs.2.2] at hmA3; framecalc using hmA3
  obtain ⟨psa0, hpsaL, hm3a⟩ := region_to_array64_sep (n := mnN + 1) (by omega)
    (by framecalc using hm3Raw : (region psaP (8 * (mnN + 1)) ⋆ _) m3)
  obtain ⟨psb0, hpsbL, hm3b⟩ := region_to_array64_sep (n := mnN + 1) (by omega)
    (by framecalc using hm3a : (region psbP (8 * (mnN + 1)) ⋆ _) m3)
  obtain ⟨psc0, hpscL, hm3c⟩ := region_to_array64_sep (n := mnN + 1) (by omega)
    (by framecalc using hm3b : (region pscP (8 * (mnN + 1)) ⋆ _) m3)
  have hctx3 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := arF) (by framecalc using hm3c : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena arF ⋆ _) m3)
  exact ⟨psa0, psb0, psc0, hpsaL, hpsbL, hpscL, hInvF,
    by unfold CompOpHeap; framecalc using hctx3⟩

private theorem comp_op_release {ctx pool arena psaP psbP pscP : BitVec 64}
    {stE : PoolState} {ar arF : ArenaState} {mnN : Nat}
    {aE bE cE : List (BitVec 64)} {dBin : BitVec 64 → Prop} {binPred OutP : Mem 64 → Prop}
    {mE : Mem 64}
    (hmn58 : mnN < 2 ^ 58)
    (hInvF : CompArenaFrameInv ar arF
      (fun k => inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
        inRange pscP (8 * (mnN + 1)) k ∨ dBin k))
    (hl1 : aE.length = mnN + 1) (hl2 : bE.length = mnN + 1) (hl3 : cE.length = mnN + 1)
    (hBinDom : ∀ m', binPred m' → MemDom dBin m')
    (hmE : (FlintPolyCtxPtrs ctx pool arena stE arF ⋆ array64 psaP aE ⋆ array64 psbP bE ⋆
      array64 pscP cE ⋆ binPred ⋆ MemDom ar.retired ⋆ OutP) mE) :
    storeOk mE i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena stE ar ⋆ OutP)
      (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hctxE := flintPolyCtxPtrs_unpack
    (by framecalc using hmE : (FlintPolyCtxPtrs ctx pool arena stE arF ⋆ _) mE)
  have hm1 := array64_to_memDom_sep (by omega) hl1
    (by framecalc using hctxE : (array64 psaP aE ⋆ _) mE)
  have hm2 := array64_to_memDom_sep (by omega) hl2
    (by framecalc using hm1 : (array64 psbP bE ⋆ _) mE)
  have hm3 := array64_to_memDom_sep (by omega) hl3
    (by framecalc using hm2 : (array64 pscP cE ⋆ _) mE)
  have hm4 := sep_mono hBinDom (by framecalc using hm3 : (binPred ⋆ _) mE)
  have hm5 := memDom_merge (by framecalc using hm4 :
    (MemDom (inRange pscP (8 * (mnN + 1))) ⋆ MemDom dBin ⋆ _) mE)
  have hm6 := memDom_merge (by framecalc using hm5 :
    (MemDom (inRange psbP (8 * (mnN + 1))) ⋆ _ ⋆ _) mE)
  have hm7 := memDom_merge (by framecalc using hm6 :
    (MemDom (inRange psaP (8 * (mnN + 1))) ⋆ _ ⋆ _) mE)
  obtain ⟨hstTop, hmRel⟩ := comp_arena_release_of_inv (arenaPtr := arena) (m := mE) hInvF
    (by framecalc using hm7)
  exact ⟨hstTop, flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := stE) (ar := ar) (m := storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
    (by framecalc using hmRel)⟩

private theorem comp_op_prod_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    {ctx pool arena psaP psbP pscP : BitVec 64}
    {st st1 st2 : PoolState} {ar arF : ArenaState} {mnN : Nat}
    {psa1 psb1 psc0 : List (BitVec 64)} {PA PB psaZ psbZ : FmpzPoly}
    {binPred : Mem 64 → Prop} {Extra : PoolState → Mem 64 → Prop}
    {m2 : Mem 64} {JAfter : Cont [i64]}
    (hExM : ∀ {s1 s2 m}, s1.Extends s2 → Extra s1 m → Extra s2 m)
    (hmonA : zPolyIsMonic PA) (hmonB : zPolyIsMonic PB)
    (hPA2 : 2 ≤ PA.length) (hPB2 : 2 ≤ PB.length)
    (hmn : mnN = (PA.length - 1) * (PB.length - 1)) (hmn56 : mnN < 2 ^ 56)
    (hmnNat : (BitVec.ofNat 64 mnN).toNat = mnN)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (hExt12 : st1.Extends st2)
    (hpsa1L : psa1.length = mnN + 1) (hpsb1L : psb1.length = mnN + 1)
    (hpsc0L : psc0.length = mnN + 1)
    (hpsaZL : psaZ.length = mnN + 1) (hpsbZL : psbZ.length = mnN + 1)
    (hdPsa : BigIntListDenotes st1 psa1 psaZ) (hdPsb : BigIntListDenotes st2 psb1 psbZ)
    (hpsaVals : ∀ r, r ≤ mnN → psaZ.getD r 0 = zPolyPowerSumSpec PA r)
    (hpsbVals : ∀ r, r ≤ mnN → psbZ.getD r 0 = zPolyPowerSumSpec PB r)
    (hm2 : CompOpHeap ctx pool arena psaP psbP pscP st2 ar arF psa1 psb1 psc0
      binPred Extra m2)
    (hAfter : ∀ (okB : BitVec 64) (stB : PoolState) (pscB : List (BitVec 64)) (pscZB : List Int)
      (mB : Mem 64),
      stB.Wf → st.Extends stB → (okB = 0#64 ∨ okB = 1#64) → pscB.length = mnN + 1 →
      (okB = 1#64 → pscZB.length = mnN + 1 ∧ BigIntListDenotes stB pscB pscZB ∧
        ∀ r, r < mnN + 1 → (pscZB.getD r 0 : Rat) =
          qMatTrace (qMatPow (kroneckerProd (companionMat (zPolyToQ PA))
            (companionMat (zPolyToQ PB))) r)) →
      CompOpHeap ctx pool arena psaP psbP pscP stB ar arF psa1 psb1 pscB
        binPred Extra mB →
      JAfter (okB, ()) mB) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump JAfter (Arg.var p.1, ())) Blocks.nil) fun Js =>
        Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool (by decide),
                      args := (Arg.var p.1, Arg.var (BitVec.ofNat 64 mnN), ()) } fun p_32 =>
          Expr.jnz (Arg.var p_32.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p.1, Arg.imm 8, ()) } fun p_33 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var psaP, Arg.var p_33.1, ()) } fun p_34 =>
             Expr.load i64 (Arg.var p_34.1) fun ld =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p.1, Arg.imm 8, ()) } fun p_35 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var psbP, Arg.var p_35.1, ()) } fun p_36 =>
             Expr.load i64 (Arg.var p_36.1) fun ld_3 =>
             Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_37 =>
               Expr.let_ { sig := [i64, i64],
                           code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                           args := (Arg.var p_37.1, Arg.imm 0, ()) } fun p_38 =>
               Expr.jnz (Arg.var p_38.1) (Expr.jump Js.1 (Arg.imm 0, Arg.var p.1, ()))
                 (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p.1, Arg.imm 8, ()) } fun p_39 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pscP, Arg.var p_39.1, ()) } fun p_40 =>
                  Expr.store (t := i64) (Arg.var p_37.1) (Arg.var p_40.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var p.1, Arg.imm 1, ()) } fun p =>
                     Expr.jump Js_1.1 (Arg.var p.1, ())))) Blocks.nil)
               fun Js =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                           args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
               Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 1, ()))
                 (Expr.let_ { sig := [i64, i64],
                              code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                              args := (Arg.var ld_3, Arg.imm 1, ()) } fun p =>
                  Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 1, ()))
                    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                      (Arg.var pool, Arg.var ld, Arg.var ld_3, ()) fun p =>
                     Expr.jump Js.1 (Arg.var p.1, ()))))
            (Expr.jump Js.1 (Arg.imm 1, Arg.var p.1, ()))) Blocks.nil)
          (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))) m2 := by
  let tgt := fun r => qMatTrace (qMatPow (kroneckerProd (companionMat (zPolyToQ PA))
    (companionMat (zPolyToQ PB))) r)
  fjoin_vars (inv := fun okB kDummy mB =>
    ∃ (stB : PoolState) (pscB : List (BitVec 64)) (pscZB : List Int),
      stB.Wf ∧ st.Extends stB ∧ (okB = 0#64 ∨ okB = 1#64) ∧ pscB.length = mnN + 1 ∧
      (okB = 1#64 → pscZB.length = mnN + 1 ∧ BigIntListDenotes stB pscB pscZB ∧
        ∀ r, r < mnN + 1 → (pscZB.getD r 0 : Rat) = tgt r) ∧
      CompOpHeap ctx pool arena psaP psbP pscP stB ar arF psa1 psb1 pscB
        binPred Extra mB)
  · rintro ⟨stB, pscB, pscZB, hwfB, hExt0B, hokB01, hpscBL, hinvB, hmB⟩
    exact hAfter okB stB pscB pscZB mB hwfB hExt0B hokB01 hpscBL hinvB hmB
  · have hJBrk := hJ; fwhile_vars (μ := fun k => mnN + 1 - k.toNat)
      (inv := fun k mK =>
        ∃ (stK : PoolState) (pscK : List (BitVec 64)) (pscZK : List Int),
          stK.Wf ∧ st.Extends stK ∧ st2.Extends stK ∧ k.toNat ≤ mnN + 1 ∧
          pscK.length = mnN + 1 ∧ pscZK.length = k.toNat ∧
          BigIntListDenotes stK (pscK.take k.toNat) pscZK ∧
          (∀ r, r < k.toNat → (pscZK.getD r 0 : Rat) = tgt r) ∧
          CompOpHeap ctx pool arena psaP psbP pscP stK ar arF psa1 psb1 pscK
            binPred Extra mK)
    · rintro ⟨stK, pscK, pscZK, hwfK, hExt0K, hExt2K, hkLe, hpscKL, hpscZKL, hdPscK, hpscTr, hmK⟩
      fbranch hkLeMN hkGtMN
      · rw [hmnNat] at hkLeMN
        have hldPa : loadVal mK i64 (psaP + k * 8#64) = some (psa1[k.toNat]'(by omega)) :=
          array64_load_idx (by omega) (by unfold CompOpHeap at hmK; framecalc using hmK)
        have hldPb : loadVal mK i64 (psbP + k * 8#64) = some (psb1[k.toNat]'(by omega)) :=
          array64_load_idx (by omega) (by unfold CompOpHeap at hmK; framecalc using hmK)
        have hdPaK : BigInt.Denotes stK (psa1[k.toNat]'(by omega)) (psaZ.getD k.toNat 0) := by
          rw [list_getD_lt (by omega)]
          exact BigInt.Denotes.mono (PoolState.Extends.trans hExt12 hExt2K)
            (BigIntListDenotes.getElem hdPsa k.toNat (by omega) (by omega))
        have hdPbK : BigInt.Denotes stK (psb1[k.toNat]'(by omega)) (psbZ.getD k.toNat 0) := by
          rw [list_getD_lt (by omega)]; exact BigInt.Denotes.mono hExt2K
            (BigIntListDenotes.getElem hdPsb k.toNat (by omega) (by omega))
        have hk1Nat := comp_bv64_add1 (x := k) (by omega)
        have hprodTr : ((psaZ.getD k.toNat 0 * psbZ.getD k.toNat 0 : Int) : Rat) = tgt k.toNat :=
          comp_op_prod_sk_trace hmonA hmonB hPA2 hPB2 hmn hkLeMN hpsaVals hpsbVals
        refine ⟨psa1[k.toNat]'(by omega), hldPa, psb1[k.toNat]'(by omega), hldPb, ?_⟩
        fjoin_vars (inv := fun pH mP =>
          ∃ stP : PoolState, stP.Wf ∧ stK.Extends stP ∧
            (pH = 0#64 ∨ BigInt.Denotes stP pH (psaZ.getD k.toNat 0 * psbZ.getD k.toNat 0)) ∧
            CompOpHeap ctx pool arena psaP psbP pscP stP ar arF psa1 psb1 pscK
              binPred Extra mP)
        · rintro ⟨stP, hwfP, hExtKP, hpRes, hmP⟩
          have hExt0P := PoolState.Extends.trans hExt0K hExtKP
          have hExt2P := PoolState.Extends.trans hExt2K hExtKP; fbranch hp0 hpNz
          · exact hJBrk 0#64 k mP ⟨stP, pscK, pscZK, hwfP, hExt0P, Or.inl rfl, hpscKL,
              fun h => absurd h (by decide), hmP⟩
          · obtain ⟨hsPsc, hmPsc⟩ := array64_store_idx (i := k) (v := pH) (by omega)
              (by unfold CompOpHeap at hmP; framecalc using hmP : (array64 pscP pscK ⋆ _) mP)
            obtain ⟨hL', hD', hT'⟩ := comp_ps_append (by omega) hpscZKL
              (BigIntListDenotes.mono hExtKP hdPscK) (hpRes.resolve_left hpNz) hpscTr hprodTr
            wp_unfold; refine ⟨hsPsc, hBack (k + 1#64) _ (by omega)
              ⟨stP, pscK.set k.toNat pH, pscZK ++ [psaZ.getD k.toNat 0 * psbZ.getD k.toNat 0],
               hwfP, hExt0P, hExt2P, by omega, by simp [hpscKL], by rw [hk1Nat]; exact hL',
               by rw [hk1Nat]; exact hD', by rw [hk1Nat]; exact hT',
               by unfold CompOpHeap; framecalc using hmPsc⟩⟩
        · fbranch ha0 haNz
          · exact hJ 1#64 mK ⟨stK, hwfK, PoolState.Extends.refl stK,
              Or.inr (by rw [(BigInt.Denotes.eq_one_iff hdPaK).mp ha0, Int.zero_mul]
                         exact BigInt.Denotes.zero stK), hmK⟩
          · fbranch hb0 hbNz
            · exact hJ 1#64 mK ⟨stK, hwfK, PoolState.Extends.refl stK,
                Or.inr (by rw [(BigInt.Denotes.eq_one_iff hdPbK).mp hb0, Int.mul_zero]
                           exact BigInt.Denotes.zero stK), hmK⟩
            · have hctxK := flintPolyCtxPtrs_unpack hmK
              refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stK, psaZ.getD k.toNat 0, psbZ.getD k.toNat 0, _, hwfK, hdPaK, hdPbK,
                by framecalc using hctxK, ?_⟩
              dsimp only; intro pH stP mP hwfP hExtKP hpRes hmP
              have hmPB := sep_mono (P' := Extra stP) (fun _ => hExM hExtKP)
                (by framecalc using hmP : (Extra stK ⋆ _) mP)
              have hctxP := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := stP) (ar := arF) (m := mP) (by framecalc using hmPB)
              exact hJ pH mP ⟨stP, hwfP, hExtKP, hpRes, by unfold CompOpHeap; framecalc using hctxP⟩
      · rw [hmnNat] at hkGtMN; have hkEnd : k.toNat = mnN + 1 := by omega
        rw [hkEnd, List.take_of_length_le (by omega)] at hdPscK; rw [hkEnd] at hpscZKL hpscTr
        exact hJBrk 1#64 k mK ⟨stK, pscK, pscZK, hwfK, hExt0K, Or.inr rfl, hpscKL,
          fun _ => ⟨hpscZKL, hdPscK, hpscTr⟩, hmK⟩
    · exact hJ 0#64 m2 ⟨st2, psc0, [], hwf2, hExt02, PoolState.Extends.refl st2,
        Nat.zero_le _, hpsc0L, rfl, trivial, fun _ h => absurd h (Nat.not_lt_zero _), hm2⟩
private abbrev opPascalExpr (pool binP okK km1 : BitVec 64) (JBrk : Cont [i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_40 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                args := (Arg.var p_40.1, Arg.imm 1, ()) } fun p_41 =>
    Expr.jnz (Arg.var p_41.1)
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p_40.1, Arg.imm 8, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var binP, Arg.var p.1, ()) } fun p =>
       Expr.load i64 (Arg.var p.1) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var p_40.1, Arg.imm 1, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p.1, Arg.imm 8, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var binP, Arg.var p.1, ()) } fun p =>
       Expr.load i64 (Arg.var p.1) fun ld_3 =>
       Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_add"
         (Arg.var pool, Arg.var ld, Arg.var ld_3, ()) fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                   args := (Arg.var p.1, Arg.imm 0, ()) } fun p_42 =>
       Expr.jnz (Arg.var p_42.1) (Expr.jump JBrk (Arg.imm 0, Arg.var p_40.1, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_40.1, Arg.imm 8, ()) } fun p_43 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var binP, Arg.var p_43.1, ()) } fun p_44 =>
          Expr.store (t := i64) (Arg.var p.1) (Arg.var p_44.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var p_40.1, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_2.1 (Arg.var p.1, ()))))
      (Expr.jump JBrk (Arg.var okK, Arg.var p_40.1, ()))) Blocks.nil)
    (fun Js => Expr.jump Js.1 (Arg.var km1, ()))

private theorem comp_op_sum_pascal_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    {ctx pool arena psaP psbP pscP binP okK k : BitVec 64}
    {st st2 stK : PoolState} {ar arF : ArenaState} {mnN : Nat}
    {psa1 psb1 pscK binK0 : List (BitVec 64)}
    {Extra : PoolState → Mem 64 → Prop} {mK : Mem 64} {JBrk : Cont [i64, i64]}
    (hExM : ∀ {s1 s2 m}, s1.Extends s2 → Extra s1 m → Extra s2 m)
    (hk1 : 1 ≤ k.toNat) (hkLe : k.toNat ≤ mnN) (hokK1 : okK = 1#64)
    (hwfK : stK.Wf) (hExt0K : st.Extends stK) (hExt2K : st2.Extends stK)
    (hbinL0 : binK0.length = mnN + 1)
    (hlo0 : ∀ j, j ≤ k.toNat - 1 →
      BigInt.Denotes stK (binK0.getD j 0#64) (nat_choose_rec (k.toNat - 1) j : Int))
    (hhi0 : BigInt.Denotes stK (binK0.getD k.toNat 0#64) (nat_choose_rec k.toNat k.toNat : Int))
    (hmK : CompOpHeap ctx pool arena psaP psbP pscP stK ar arF psa1 psb1 pscK
      (array64 binP binK0) Extra mK)
    (hBrk : ∀ (okR rEnd : BitVec 64) (stR : PoolState) (binR : List (BitVec 64)) (mR : Mem 64),
      stR.Wf → st.Extends stR → st2.Extends stR → stK.Extends stR →
      (okR = 0#64 ∨ okR = 1#64) → binR.length = mnN + 1 →
      (okR = 1#64 → ∀ j, j ≤ k.toNat →
        BigInt.Denotes stR (binR.getD j 0#64) (nat_choose_rec k.toNat j : Int)) →
      CompOpHeap ctx pool arena psaP psbP pscP stR ar arF psa1 psb1 pscK
        (array64 binP binR) Extra mR →
      JBrk (okR, rEnd, ()) mR) :
    wp Γ Q X (opPascalExpr pool binP okK (k - 1#64) JBrk) mK := by
  have hkm1 := comp_bv64_sub1 hk1
  fwhile_vars (μ := fun r => r.toNat)
    (inv := fun r mR =>
      ∃ (stR : PoolState) (binR : List (BitVec 64)),
        stR.Wf ∧ st.Extends stR ∧ st2.Extends stR ∧ stK.Extends stR ∧
        r.toNat ≤ k.toNat - 1 ∧ binR.length = mnN + 1 ∧
        (∀ j, j ≤ r.toNat →
          BigInt.Denotes stR (binR.getD j 0#64) (nat_choose_rec (k.toNat - 1) j : Int)) ∧
        (∀ j, r.toNat < j → j ≤ k.toNat →
          BigInt.Denotes stR (binR.getD j 0#64) (nat_choose_rec k.toNat j : Int)) ∧
        CompOpHeap ctx pool arena psaP psbP pscP stR ar arF psa1 psb1 pscK
          (array64 binP binR) Extra mR)
  · rintro ⟨stR, binR, hwfR, hExt0R, hExt2R, hExtKR, hrLe, hbinRL, hloR, hhiR, hmR⟩
    fbranch hrGe1 hr0
    · have hrPos : 1 ≤ r.toNat := hrGe1
      have hrm1 := comp_bv64_sub1 hrPos
      have hldBr : loadVal mR i64 (binP + r * 8#64) = some (binR[r.toNat]'(by omega)) :=
        array64_load_idx (m := mR) (xs := binR) (by omega)
          (by unfold CompOpHeap at hmR; framecalc using hmR)
      have hldBrm1 : loadVal mR i64 (binP + (r - 1#64) * 8#64) =
          some (binR[r.toNat - 1]'(by omega)) := by
        have h := array64_load_idx (m := mR) (xs := binR) (i := r - 1#64) (by rw [hrm1]; omega)
          (by unfold CompOpHeap at hmR; framecalc using hmR)
        simpa [hrm1] using h
      have hctxR := flintPolyCtxPtrs_unpack hmR
      refine ⟨binR[r.toNat]'(by omega), hldBr, binR[r.toNat - 1]'(by omega), hldBrm1, ?_⟩
      refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
      refine ⟨stR, (nat_choose_rec (k.toNat - 1) r.toNat : Int),
        (nat_choose_rec (k.toNat - 1) (r.toNat - 1) : Int), _, hwfR,
        by have h := hloR r.toNat (Nat.le_refl _); rwa [list_getD_lt (by omega)] at h,
        by have h := hloR (r.toNat - 1) (by omega); rwa [list_getD_lt (by omega)] at h,
        by framecalc using hctxR, ?_⟩
      dsimp only; intro bnH stR1 mR1 hwfR1 hExtRR1 hbnRes hmR1
      have hExt0R1 := PoolState.Extends.trans hExt0R hExtRR1
      have hExt2R1 := PoolState.Extends.trans hExt2R hExtRR1
      have hExtKR1 := PoolState.Extends.trans hExtKR hExtRR1
      have hmR1B := sep_mono (P' := Extra stR1) (fun _ => hExM hExtRR1)
        (by framecalc using hmR1 : (Extra stR ⋆ _) mR1)
      have hctxR1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
        (arenaPtr := arena) (st := stR1) (ar := arF) (m := mR1) (by framecalc using hmR1B)
      fbranch hbn0 hbnNz
      · exact hBrk 0#64 r stR1 binR mR1 hwfR1 hExt0R1 hExt2R1 hExtKR1 (Or.inl rfl) hbinRL
          (fun h => absurd h (by decide)) (by unfold CompOpHeap; framecalc using hctxR1)
      · have hbnDen : BigInt.Denotes stR1 bnH (nat_choose_rec k.toNat r.toNat : Int) := by
          have h1 := hbnRes.resolve_left hbnNz; rwa [comp_choose_pascal hk1 hrPos] at h1
        obtain ⟨hsBr, hmR2⟩ := array64_store_idx (i := r) (v := bnH) (by omega)
          (by framecalc using hctxR1 : (array64 binP binR ⋆ _) mR1)
        wp_unfold; refine ⟨hsBr, hBack (r - 1#64) _ (by omega) ⟨stR1, binR.set r.toNat bnH, hwfR1,
          hExt0R1, hExt2R1, hExtKR1, by omega, by simp [hbinRL], fun j hj => ?_,
          fun j hj1 hj2 => ?_, by unfold CompOpHeap; framecalc using hmR2⟩⟩
        · rw [hrm1] at hj
          rw [list_getD_lt (by simp [hbinRL]; omega), List.getElem_set_ne (by omega : r.toNat ≠ j),
            ← list_getD_lt (by omega)]
          exact BigInt.Denotes.mono hExtRR1 (hloR j (by omega))
        · rw [hrm1] at hj1; rw [list_getD_lt (by simp [hbinRL]; omega)]
          by_cases hjr : j = r.toNat
          · subst hjr; simpa using hbnDen
          · rw [List.getElem_set_ne (by omega : r.toNat ≠ j), ← list_getD_lt (by omega)]
            exact BigInt.Denotes.mono hExtRR1 (hhiR j (by omega) hj2)
    · have hr0N : r.toNat = 0 := by change r.toNat < 1 at hr0; omega
      refine hBrk okK r stR binR mR hwfR hExt0R hExt2R hExtKR (Or.inr hokK1) hbinRL
        (fun _ j hj => ?_) hmR
      by_cases hj0 : j = 0
      · subst hj0; have h0 := hloR 0 (by omega)
        have hc0 : nat_choose_rec (k.toNat - 1) 0 = nat_choose_rec k.toNat 0 := by
          cases hk' : k.toNat with | zero => omega | succ t => simp [nat_choose_rec]
        rwa [hc0] at h0
      · exact hhiR j (by omega) hj
  · exact hJ (k - 1#64) mK ⟨stK, binK0, hwfK, hExt0K, hExt2K, PoolState.Extends.refl stK,
      by rw [hkm1]; exact Nat.le_refl _, hbinL0, fun j hj => hlo0 j (by rw [hkm1] at hj; exact hj),
      fun j hj1 hj2 => by
        rw [show j = k.toNat by rw [hkm1] at hj1; omega]; exact hhi0, hmK⟩
private abbrev opConvExpr (pool psaP psbP binP okR k : BitVec 64) (JBrk : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]]) (fun Js_2 => Blocks.cons (fun p_41 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool (by decide),
                args := (Arg.var p_41.1, Arg.var k, ()) } fun p_42 =>
    Expr.jnz (Arg.var p_42.1)
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                   args := (Arg.var okR, Arg.imm 0, ()) } fun p_43 =>
       Expr.jnz (Arg.var p_43.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_41.1, Arg.imm 8, ()) } fun p_44 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var psaP, Arg.var p_44.1, ()) } fun p_45 =>
          Expr.load i64 (Arg.var p_45.1) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                      args := (Arg.var k, Arg.var p_41.1, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.1, Arg.imm 8, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var psbP, Arg.var p.1, ()) } fun p =>
          Expr.load i64 (Arg.var p.1) fun ld_3 =>
          Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_41.1, Arg.imm 1, ()) } fun p_46 =>
            Expr.jump Js_2.1 (Arg.var p_46.1, Arg.var p.2.1, ())) Blocks.nil)
            fun Js_3 =>
            Expr.let_ { sig := [i64, i64],
                        code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
            Expr.jnz (Arg.var p.1)
              (Expr.let_ { sig := [i64, i64],
                           code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                           args := (Arg.var ld_3, Arg.imm 1, ()) } fun p =>
               Expr.jnz (Arg.var p.1)
                 (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                    (Arg.var pool, Arg.var ld, Arg.var ld_3, ()) fun p =>
                  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                      Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var p.1, Arg.imm 0, ()) } fun p_46 =>
                      Expr.jnz (Arg.var p_46.1)
                        (Expr.jump JBrk (Arg.imm 0, Arg.var p_41.1, Arg.var p.1, ()))
                        (Expr.jump Js_3.1 (Arg.var okR, Arg.var p.1, ()))) Blocks.nil)
                      fun Js =>
                      Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var p.1, Arg.imm 0, ()) } fun p_46 =>
                      Expr.jnz (Arg.var p_46.1) (Expr.jump Js.1 (Arg.imm 0, ()))
                        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_add"
                          (Arg.var pool, Arg.var p_41.2.1, Arg.var p.1, ()) fun p =>
                         Expr.jump Js.1 (Arg.var p.1, ()))) Blocks.nil)
                    fun Js =>
                    Expr.let_ { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                args := (Arg.var p.1, Arg.imm 0, ()) } fun p_46 =>
                    Expr.jnz (Arg.var p_46.1)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var p_41.1, Arg.imm 8, ()) } fun p_47 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var binP, Arg.var p_47.1, ()) } fun p_48 =>
                       Expr.load i64 (Arg.var p_48.1) fun ld =>
                       Expr.let_ { sig := [i64, i64],
                                   code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                   args := (Arg.var ld, Arg.imm 3, ()) } fun p_49 =>
                       Expr.jnz (Arg.var p_49.1)
                         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p_41.1, Arg.imm 8, ()) } fun p_50 =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var binP, Arg.var p_50.1, ()) } fun p_51 =>
                          Expr.load i64 (Arg.var p_51.1) fun ld =>
                          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                            (Arg.var pool, Arg.var p.1, Arg.var ld, ()) fun p =>
                          Expr.jump Js.1 (Arg.var p.1, ()))
                         (Expr.jump Js.1 (Arg.var p.1, ())))
                      (Expr.jump Js.1 (Arg.var p.1, ())))
                 (Expr.jump Js_3.1 (Arg.var okR, Arg.var p_41.2.1, ())))
              (Expr.jump Js_3.1 (Arg.var okR, Arg.var p_41.2.1, ())))
         (Expr.jump JBrk (Arg.var okR, Arg.var p_41.1, Arg.var p_41.2.1, ())))
      (Expr.jump JBrk (Arg.var okR, Arg.var p_41.1, Arg.var p_41.2.1, ()))) Blocks.nil)
    (fun Js => Expr.jump Js.1 (Arg.imm 0, Arg.imm 1, ()))

private theorem comp_op_sum_conv_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    {ctx pool arena psaP psbP pscP binP okR k : BitVec 64}
    {st st1 st2 stK stR : PoolState} {ar arF : ArenaState} {mnN : Nat}
    {psa1 psb1 pscK binR : List (BitVec 64)} {psaZ psbZ : FmpzPoly}
    {Extra : PoolState → Mem 64 → Prop} {mR : Mem 64} {JBrk : Cont [i64, i64, i64]}
    (hExM : ∀ {s1 s2 m}, s1.Extends s2 → Extra s1 m → Extra s2 m)
    (hmn56 : mnN < 2 ^ 56) (hkLe : k.toNat ≤ mnN)
    (hokR01 : okR = 0#64 ∨ okR = 1#64)
    (hwfR : stR.Wf) (hExt0R : st.Extends stR) (hExt12 : st1.Extends st2)
    (hExt2R : st2.Extends stR) (hExtKR : stK.Extends stR)
    (hpsa1L : psa1.length = mnN + 1) (hpsb1L : psb1.length = mnN + 1)
    (hbinRL : binR.length = mnN + 1)
    (hpsaZL : psaZ.length = mnN + 1) (hpsbZL : psbZ.length = mnN + 1)
    (hdPsa : BigIntListDenotes st1 psa1 psaZ) (hdPsb : BigIntListDenotes st2 psb1 psbZ)
    (hbinFull : okR = 1#64 → ∀ j, j ≤ k.toNat →
      BigInt.Denotes stR (binR.getD j 0#64) (nat_choose_rec k.toNat j : Int))
    (hmR : CompOpHeap ctx pool arena psaP psbP pscP stR ar arF psa1 psb1 pscK
      (array64 binP binR) Extra mR)
    (hBrk : ∀ (okC rC accC : BitVec 64) (stC : PoolState) (mC : Mem 64),
      stC.Wf → st.Extends stC → st2.Extends stC → stK.Extends stC → stR.Extends stC →
      (okC = 0#64 ∨ okC = 1#64) →
      (okC = 1#64 → okR = 1#64 ∧ BigInt.Denotes stC accC
        (intSum (fun j => (nat_choose_rec k.toNat j : Int) *
          (psaZ.getD j 0 * psbZ.getD (k.toNat - j) 0)) (k.toNat + 1))) →
      CompOpHeap ctx pool arena psaP psbP pscP stC ar arF psa1 psb1 pscK
        (array64 binP binR) Extra mC →
      JBrk (okC, rC, accC, ()) mC) :
    wp Γ Q X (opConvExpr pool psaP psbP binP okR k JBrk) mR := by
  let term := fun j => (nat_choose_rec k.toNat j : Int) *
    (psaZ.getD j 0 * psbZ.getD (k.toNat - j) 0)
  fwhile_vars (μ := fun r _ => k.toNat + 1 - r.toNat) (inv := fun r acc mC =>
      ∃ stC : PoolState,
        stC.Wf ∧ st.Extends stC ∧ st2.Extends stC ∧ stK.Extends stC ∧ stR.Extends stC ∧
        r.toNat ≤ k.toNat + 1 ∧
        (okR = 1#64 → BigInt.Denotes stC acc (intSum term r.toNat)) ∧
        CompOpHeap ctx pool arena psaP psbP pscP stC ar arF psa1 psb1 pscK
          (array64 binP binR) Extra mC)
  · rintro ⟨stC, hwfC, hExt0C, hExt2C, hExtKC, hExtRC, hrLeC, hdAccC, hmC⟩; fbranch hrLeK hrGtK
    · fbranch hokRNz hokR0
      · have hokR1 : okR = 1#64 := hokR01.resolve_left hokRNz; have hdAcc1 := hdAccC hokR1
        have hldPsa : loadVal mC i64 (psaP + r * 8#64) = some (psa1[r.toNat]'(by omega)) :=
          array64_load_idx (by omega) (by unfold CompOpHeap at hmC; framecalc using hmC)
        have hkrSub : (k - r).toNat = k.toNat - r.toNat :=
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hrLeK)
        have hldPsb : loadVal mC i64 (psbP + (k - r) * 8#64) =
            some (psb1[k.toNat - r.toNat]'(by omega)) := by
          have h := array64_load_idx (m := mC) (xs := psb1) (i := k - r) (by rw [hkrSub]; omega)
            (by unfold CompOpHeap at hmC; framecalc using hmC)
          simpa [hkrSub] using h
        have hdPaR : BigInt.Denotes stC (psa1[r.toNat]'(by omega)) (psaZ.getD r.toNat 0) := by
          rw [list_getD_lt (by omega)]
          exact BigInt.Denotes.mono (PoolState.Extends.trans hExt12 hExt2C)
            (BigIntListDenotes.getElem hdPsa r.toNat (by omega) (by omega))
        have hdPbR : BigInt.Denotes stC (psb1[k.toNat - r.toNat]'(by omega))
            (psbZ.getD (k.toNat - r.toNat) 0) := by
          rw [list_getD_lt (by omega)]; exact BigInt.Denotes.mono hExt2C
            (BigIntListDenotes.getElem hdPsb (k.toNat - r.toNat) (by omega) (by omega))
        have hr1 := comp_bv64_add1 (x := r) (by omega)
        refine ⟨psa1[r.toNat]'(by omega), hldPsa, psb1[k.toNat - r.toNat]'(by omega), hldPsb, ?_⟩
        fjoin_vars (inv := fun okDummy accN mN =>
          ∃ stN : PoolState,
            stN.Wf ∧ st.Extends stN ∧ st2.Extends stN ∧ stK.Extends stN ∧ stR.Extends stN ∧
            BigInt.Denotes stN accN (intSum term (r.toNat + 1)) ∧
            CompOpHeap ctx pool arena psaP psbP pscP stN ar arF psa1 psb1 pscK
              (array64 binP binR) Extra mN)
        · rintro ⟨stN, hwfN, hExt0N, hExt2N, hExtKN, hExtRN, hdN, hmN⟩
          exact hBack (r + 1#64) accN mN (by omega)
            ⟨stN, hwfN, hExt0N, hExt2N, hExtKN, hExtRN, by omega,
             fun _ => by rw [hr1]; exact hdN, hmN⟩
        · have hJStep := hJ
          fbranch haNz ha0
          · fbranch hbNz hb0
            · have hctxC := flintPolyCtxPtrs_unpack hmC
              refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stC, psaZ.getD r.toNat 0, psbZ.getD (k.toNat - r.toNat) 0, _, hwfC,
                hdPaR, hdPbR, by framecalc using hctxC, ?_⟩
              dsimp only; intro t1 stC1 mC1 hwfC1 hExtCC1 ht1Res hmC1
              have hmC1B := sep_mono (P' := Extra stC1) (fun _ => hExM hExtCC1)
                (by framecalc using hmC1 : (Extra stC ⋆ _) mC1)
              have hldBinR : loadVal mC1 i64 (binP + r * 8#64) =
                  some (binR[r.toNat]'(by omega)) :=
                array64_load_idx (by omega) (by framecalc using hmC1B)
              have hdBinR : BigInt.Denotes stC1 (binR[r.toNat]'(by omega))
                  (nat_choose_rec k.toNat r.toNat : Int) := by
                have h := BigInt.Denotes.mono (PoolState.Extends.trans hExtRC hExtCC1)
                  (hbinFull hokR1 r.toNat hrLeK)
                rwa [list_getD_lt (by omega)] at h
              fjoin_vars (inv := fun t2 mC2 =>
                ∃ stC2 : PoolState, stC2.Wf ∧ stC.Extends stC2 ∧
                  (t2 = 0#64 ∨ BigInt.Denotes stC2 t2 (term r.toNat)) ∧
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stC2 ⋆
                   FlintArenaAt arena arF ⋆ array64 psaP psa1 ⋆ array64 psbP psb1 ⋆
                   array64 pscP pscK ⋆ array64 binP binR ⋆ MemDom ar.retired ⋆
                   Extra stC2) mC2)
              · rintro ⟨stC2, hwfC2, hExtCC2, ht2Res, hmC2⟩
                fjoin_vars (inv := fun acc2 mC3 =>
                  ∃ stC3 : PoolState, stC3.Wf ∧ stC.Extends stC3 ∧
                    (acc2 = 0#64 ∨ BigInt.Denotes stC3 acc2 (intSum term (r.toNat + 1))) ∧
                    CompOpHeap ctx pool arena psaP psbP pscP stC3 ar arF psa1 psb1 pscK
                      (array64 binP binR) Extra mC3)
                · rintro ⟨stC3, hwfC3, hExtCC3, hacc2Res, hmC3⟩
                  fbranch hacc20 hacc2Nz
                  · exact hBrk 0#64 r acc2 stC3 mC3 hwfC3 (PoolState.Extends.trans hExt0C hExtCC3)
                      (PoolState.Extends.trans hExt2C hExtCC3)
                      (PoolState.Extends.trans hExtKC hExtCC3)
                      (PoolState.Extends.trans hExtRC hExtCC3) (Or.inl rfl)
                      (fun h => absurd h (by decide)) hmC3
                  · exact hJStep okR acc2 mC3 ⟨stC3, hwfC3, PoolState.Extends.trans hExt0C hExtCC3,
                      PoolState.Extends.trans hExt2C hExtCC3,
                      PoolState.Extends.trans hExtKC hExtCC3,
                      PoolState.Extends.trans hExtRC hExtCC3, hacc2Res.resolve_left hacc2Nz, hmC3⟩
                · fbranch ht20 ht2Nz
                  · have hctxC2 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                      (arenaPtr := arena) (st := stC2) (ar := arF) (m := mC2)
                      (by framecalc using hmC2)
                    exact hJ 0#64 mC2 ⟨stC2, hwfC2, hExtCC2, Or.inl rfl,
                      by unfold CompOpHeap; framecalc using hctxC2⟩
                  · refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stC2, _, _, _, hwfC2, BigInt.Denotes.mono hExtCC2 hdAcc1,
                      ht2Res.resolve_left ht2Nz, by framecalc using hmC2, ?_⟩
                    dsimp only; intro acc2 stC3 mC3 hwfC3 hExt23 hacc2Res hmC3
                    have hmC3B := sep_mono (P' := Extra stC3) (fun _ => hExM hExt23)
                      (by framecalc using hmC3 : (Extra stC2 ⋆ _) mC3)
                    have hctxC3 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                      (arenaPtr := arena) (st := stC3) (ar := arF) (m := mC3)
                      (by framecalc using hmC3B)
                    exact hJ acc2 mC3 ⟨stC3, hwfC3, PoolState.Extends.trans hExtCC2 hExt23,
                      hacc2Res.imp id (fun hd => by simpa [intSum] using hd),
                      by unfold CompOpHeap; framecalc using hctxC3⟩
              · fbranch ht1Nz ht10
                · have ht1Den := ht1Res.resolve_left ht1Nz
                  refine ⟨binR[r.toNat]'(by omega), hldBinR, ?_⟩
                  fbranch hbinNe3 hbin3
                  · refine ⟨binR[r.toNat]'(by omega), hldBinR, ?_⟩
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stC1, _, _, _, hwfC1, ht1Den, hdBinR, by framecalc using hmC1B, ?_⟩
                    dsimp only; intro t2 stC2 mC2 hwfC2 hExt12' ht2Res hmC2
                    have hmC2B := sep_mono (P' := Extra stC2) (fun _ => hExM hExt12')
                      (by framecalc using hmC2 : (Extra stC1 ⋆ _) mC2)
                    exact hJ t2 mC2 ⟨stC2, hwfC2, PoolState.Extends.trans hExtCC1 hExt12',
                      ht2Res.imp id (fun hd => by rwa [Int.mul_comm] at hd),
                      by framecalc using hmC2B⟩
                  · have hch1 : (nat_choose_rec k.toNat r.toNat : Int) = 1 :=
                      (BigInt.Denotes.eq_three_iff hdBinR).mp hbin3
                    exact hJ t1 mC1 ⟨stC1, hwfC1, hExtCC1,
                      Or.inr (by dsimp only [term]; rw [hch1, Int.one_mul]; exact ht1Den),
                      by framecalc using hmC1B⟩
                · exact hJ t1 mC1 ⟨stC1, hwfC1, hExtCC1, Or.inl ht10, by framecalc using hmC1B⟩
            · exact hJStep okR acc mC ⟨stC, hwfC, hExt0C, hExt2C, hExtKC, hExtRC, by
                rw [intSum]; dsimp only [term]
                rw [(BigInt.Denotes.eq_one_iff hdPbR).mp hb0, Int.mul_zero, Int.mul_zero,
                  Int.add_zero]
                exact hdAcc1, hmC⟩
          · exact hJStep okR acc mC ⟨stC, hwfC, hExt0C, hExt2C, hExtKC, hExtRC, by
              rw [intSum]; dsimp only [term]
              rw [(BigInt.Denotes.eq_one_iff hdPaR).mp ha0, Int.zero_mul, Int.mul_zero,
                Int.add_zero]
              exact hdAcc1, hmC⟩
      · exact hBrk okR r acc stC mC hwfC hExt0C hExt2C hExtKC hExtRC hokR01
          (fun h => absurd (hokR0.symm.trans h) (by decide)) hmC
    · have hrEnd : r.toNat = k.toNat + 1 := by omega
      exact hBrk okR r acc stC mC hwfC hExt0C hExt2C hExtKC hExtRC hokR01
        (fun h => ⟨h, by rw [← hrEnd]; exact hdAccC h⟩) hmC
  · exact hJ 0#64 1#64 mR ⟨stR, hwfR, hExt0R, hExt2R, hExtKR, PoolState.Extends.refl stR,
      Nat.zero_le _, fun _ => BigInt.Denotes.zero stR, hmR⟩

set_option maxHeartbeats 600000 in
private theorem comp_op_sum_wp (Γ : Env) {Q : Post [i64]} {X : XPost}
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    {ctx pool arena psaP psbP pscP binP : BitVec 64}
    {st st1 st2 : PoolState} {ar arB : ArenaState} {mnN : Nat}
    {psa1 psb1 psc0 bin0 : List (BitVec 64)} {PA PB psaZ psbZ : FmpzPoly}
    {Extra : PoolState → Mem 64 → Prop} {m2 : Mem 64} {JAfter : Cont [i64]}
    (hExM : ∀ {s1 s2 m}, s1.Extends s2 → Extra s1 m → Extra s2 m)
    (hmonA : zPolyIsMonic PA) (hmonB : zPolyIsMonic PB)
    (hPA2 : 2 ≤ PA.length) (hPB2 : 2 ≤ PB.length)
    (hmn : mnN = (PA.length - 1) * (PB.length - 1)) (hmn56 : mnN < 2 ^ 56)
    (hmnNat : (BitVec.ofNat 64 mnN).toNat = mnN)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (hExt12 : st1.Extends st2)
    (hpsa1L : psa1.length = mnN + 1) (hpsb1L : psb1.length = mnN + 1)
    (hpsc0L : psc0.length = mnN + 1) (hbin0L : bin0.length = mnN + 1)
    (hpsaZL : psaZ.length = mnN + 1) (hpsbZL : psbZ.length = mnN + 1)
    (hdPsa : BigIntListDenotes st1 psa1 psaZ) (hdPsb : BigIntListDenotes st2 psb1 psbZ)
    (hpsaVals : ∀ r, r ≤ mnN → psaZ.getD r 0 = zPolyPowerSumSpec PA r)
    (hpsbVals : ∀ r, r ≤ mnN → psbZ.getD r 0 = zPolyPowerSumSpec PB r)
    (hm2C : CompOpHeap ctx pool arena psaP psbP pscP st2 ar arB psa1 psb1 psc0
      (array64 binP bin0) Extra m2)
    (hAfter : ∀ (okS : BitVec 64) (stS : PoolState) (pscS binS : List (BitVec 64))
      (pscZS : List Int) (mS : Mem 64),
      stS.Wf → st.Extends stS → (okS = 0#64 ∨ okS = 1#64) →
      pscS.length = mnN + 1 → binS.length = mnN + 1 →
      (okS = 1#64 → pscZS.length = mnN + 1 ∧ BigIntListDenotes stS pscS pscZS ∧
        ∀ r, r < mnN + 1 → (pscZS.getD r 0 : Rat) =
          qMatTrace (qMatPow (kroneckerSum (companionMat (zPolyToQ PA))
            (companionMat (zPolyToQ PB))) r)) →
      CompOpHeap ctx pool arena psaP psbP pscP stS ar arB psa1 psb1 pscS
        (array64 binP binS) Extra mS →
      JAfter (okS, ()) mS) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
        (Arg.var pool, Arg.var (BitVec.ofNat 64 mnN), ()) fun p =>
       Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
         Expr.jump JAfter (Arg.var p.1, ())) Blocks.nil) fun Js =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                   args := (Arg.var p.1, Arg.imm 0, ()) } fun p_32 =>
       Expr.jnz (Arg.var p_32.1) (Expr.jump Js.1 (Arg.imm 0, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.imm 0, Arg.imm 8, ()) } fun p_33 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var pscP, Arg.var p_33.1, ()) } fun p_34 =>
          Expr.store (t := i64) (Arg.var p.1) (Arg.var p_34.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 0, Arg.imm 8, ()) } fun p =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var binP, Arg.var p.1, ()) } fun p =>
             Expr.store (t := i64) (Arg.imm 3) (Arg.var p.1)
               (Expr.group (sig := [[i64, i64]]) (fun Js_1 => Blocks.cons (fun p =>
                 Expr.let_ { sig := [i64, i64],
                             code := OpCode.cmp CmpOp.ule i64 Ty.bool (by decide),
                             args := (Arg.var p.2.1,
                               Arg.var (BitVec.ofNat 64 mnN), ()) } fun p_35 =>
                 Expr.jnz (Arg.var p_35.1)
                   (Expr.let_ { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                args := (Arg.var p.1, Arg.imm 0, ()) } fun p_36 =>
                    Expr.jnz (Arg.var p_36.1)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var p.2.1, Arg.imm 8, ()) } fun p_37 =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var binP, Arg.var p_37.1, ()) } fun p_38 =>
                       Expr.store (t := i64) (Arg.imm 3) (Arg.var p_38.1)
                         (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                      args := (Arg.var p.2.1, Arg.imm 1, ()) } fun p_39 =>
                          Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p_40 =>
                            Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p_41 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p.2.1, Arg.imm 8, ()) } fun p_42 =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var pscP, Arg.var p_42.1, ()) } fun p_43 =>
                              Expr.store (t := i64) (Arg.var p_41.2.2.1) (Arg.var p_43.1)
                                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var p.2.1, Arg.imm 1, ()) } fun p =>
                                 Expr.jump Js_1.1 (Arg.var p_41.1, Arg.var p.1, ()))) Blocks.nil)
                              fun Js =>
                                opConvExpr pool psaP psbP binP p_40.1 p.2.1 Js.1) Blocks.nil)
                            fun Js => opPascalExpr pool binP p.1 p_39.1 Js.1))
                      (Expr.jump Js.1 (Arg.var p.1, ())))
                   (Expr.jump Js.1 (Arg.var p.1, ()))) Blocks.nil)
                 (fun Js => Expr.jump Js.1 (Arg.imm 1, Arg.imm 1, ())))))) m2 := by
  let sumM := kroneckerSum (companionMat (zPolyToQ PA)) (companionMat (zPolyToQ PB))
  have hSumRows : sumM.rows = mnN := by
    dsimp [sumM, kroneckerSum, companionMat, zPolyToQ, FmpqMat.ofFn]; rw [hmn]
    simp [List.length_map]
  have hctx2 := flintPolyCtxPtrs_unpack hm2C
  refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, _, hwf2, by framecalc using hctx2, ?_⟩
  dsimp only; intro p0H st3 m3 hwf3 hExt23 hp0Res hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  have hm3B := sep_mono (P' := Extra st3) (fun _ => hExM hExt23)
    (by framecalc using hm3 : (Extra st2 ⋆ _) m3)
  have hm3C : CompOpHeap ctx pool arena psaP psbP pscP st3 ar arB
      psa1 psb1 psc0 (array64 binP bin0) Extra m3 := by
    have h := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
      (arenaPtr := arena) (st := st3) (ar := arB) (m := m3) (by framecalc using hm3B)
    unfold CompOpHeap; framecalc using h
  fjoin_vars (inv := fun okS mS =>
    ∃ (stS : PoolState) (pscS binS : List (BitVec 64)) (pscZS : List Int),
      stS.Wf ∧ st.Extends stS ∧ (okS = 0#64 ∨ okS = 1#64) ∧
      pscS.length = mnN + 1 ∧ binS.length = mnN + 1 ∧
      (okS = 1#64 → pscZS.length = mnN + 1 ∧ BigIntListDenotes stS pscS pscZS ∧
        ∀ r, r < mnN + 1 → (pscZS.getD r 0 : Rat) = qMatTrace (qMatPow sumM r)) ∧
      CompOpHeap ctx pool arena psaP psbP pscP stS ar arB psa1 psb1 pscS
        (array64 binP binS) Extra mS)
  · rintro ⟨stS, pscS, binS, pscZS, hwfS, hExt0S, hokS01, hpscSL, hbinSL, hinvS, hmS⟩
    exact hAfter okS stS pscS binS pscZS mS hwfS hExt0S hokS01 hpscSL hbinSL hinvS hmS
  · have hJSum := hJ; fbranch hp00 hp0Nz
    · exact hJSum 0#64 m3 ⟨st3, psc0, bin0, [], hwf3, hExt03, Or.inl rfl, hpsc0L,
        hbin0L, fun h => absurd h (by decide), hm3C⟩
    · have hp0Den : BigInt.Denotes st3 p0H (mnN : Int) := by
        have := hp0Res.resolve_left hp0Nz
        rwa [BitVec.toInt_eq_toNat_of_lt (by rw [hmnNat]; omega), hmnNat] at this
      obtain ⟨hsP0, hm3p⟩ := array64_store_idx (i := 0#64) (v := p0H)
        (by change 0 < psc0.length; omega)
        (by unfold CompOpHeap at hm3C; framecalc using hm3C : (array64 pscP psc0 ⋆ _) m3)
      obtain ⟨hsB0, hm3b⟩ := array64_store_idx
        (m := storeMem m3 i64 (pscP + 0#64 * 8#64) p0H) (i := 0#64) (v := 3#64)
        (by change 0 < bin0.length; omega) (by framecalc using hm3p : (array64 binP bin0 ⋆ _) _)
      wp_unfold; refine ⟨hsP0, hsB0, ?_⟩
      fwhile_vars (μ := fun _ k => mnN + 1 - k.toNat)
        (inv := fun okK k mK =>
          ∃ (stK : PoolState) (pscK binK : List (BitVec 64)) (pscZK : List Int),
            stK.Wf ∧ st.Extends stK ∧ st2.Extends stK ∧
            1 ≤ k.toNat ∧ k.toNat ≤ mnN + 1 ∧ (okK = 0#64 ∨ okK = 1#64) ∧
            pscK.length = mnN + 1 ∧ binK.length = mnN + 1 ∧
            (okK = 1#64 → pscZK.length = k.toNat ∧
              BigIntListDenotes stK (pscK.take k.toNat) pscZK ∧
              (∀ r, r < k.toNat → (pscZK.getD r 0 : Rat) = qMatTrace (qMatPow sumM r)) ∧
              (∀ r, r < k.toNat → BigInt.Denotes stK (binK.getD r 0#64)
                (nat_choose_rec (k.toNat - 1) r : Int))) ∧
            CompOpHeap ctx pool arena psaP psbP pscP stK ar arB psa1 psb1
              pscK (array64 binP binK) Extra mK)
      · rintro ⟨stK, pscK, binK, pscZK, hwfK, hExt0K, hExt2K, hk1, hkLe, hokK01,
          hpscKL, hbinKL, hinvK, hmK⟩
        have hBackK := hBack; fbranch hkLeMN hkGtMN
        · rw [hmnNat] at hkLeMN; fbranch hokKNz hokK0
          · have hokK1 : okK = 1#64 := hokK01.resolve_left hokKNz
            obtain ⟨hpscZKL, hdPscK, hpscTr, hbinDen⟩ := hinvK hokK1
            obtain ⟨hsBk, hmBk⟩ := array64_store_idx (i := k) (v := 3#64) (by omega)
              (by unfold CompOpHeap at hmK; framecalc using hmK : (array64 binP binK ⋆ _) mK)
            wp_unfold; refine ⟨hsBk, ?_⟩
            fjoin_vars (inv := fun okR rDummy mR =>
              ∃ (stR : PoolState) (binR : List (BitVec 64)),
                stR.Wf ∧ st.Extends stR ∧ st2.Extends stR ∧ stK.Extends stR ∧
                (okR = 0#64 ∨ okR = 1#64) ∧ binR.length = mnN + 1 ∧
                (okR = 1#64 → ∀ j, j ≤ k.toNat →
                  BigInt.Denotes stR (binR.getD j 0#64) (nat_choose_rec k.toNat j : Int)) ∧
                CompOpHeap ctx pool arena psaP psbP pscP stR ar arB psa1
                  psb1 pscK (array64 binP binR) Extra mR)
            · rintro ⟨stR, binR, hwfR, hExt0R, hExt2R, hExtKR, hokR01, hbinRL, hbinFull, hmR⟩
              let skZ := intSum (fun j => (nat_choose_rec k.toNat j : Int) *
                (psaZ.getD j 0 * psbZ.getD (k.toNat - j) 0)) (k.toNat + 1)
              have hskTr : (skZ : Rat) = qMatTrace (qMatPow sumM k.toNat) :=
                comp_op_sum_sk_trace hmonA hmonB hPA2 hPB2 hmn hk1 hkLeMN hpsaVals hpsbVals
              fjoin_vars (inv := fun okC rDummy accC mC =>
                ∃ stC : PoolState,
                  stC.Wf ∧ st.Extends stC ∧ st2.Extends stC ∧ stK.Extends stC ∧
                  stR.Extends stC ∧ (okC = 0#64 ∨ okC = 1#64) ∧
                  (okC = 1#64 → okR = 1#64 ∧ BigInt.Denotes stC accC skZ) ∧
                  CompOpHeap ctx pool arena psaP psbP pscP stC ar arB psa1
                    psb1 pscK (array64 binP binR) Extra mC)
              · rintro ⟨stC, hwfC, hExt0C, hExt2C, hExtKC, hExtRC, hokC01, hdAccC, hmC⟩
                obtain ⟨hsPsc, hmPsc⟩ := array64_store_idx (i := k) (v := accC) (by omega)
                  (by unfold CompOpHeap at hmC; framecalc using hmC : (array64 pscP pscK ⋆ _) mC)
                have hk1Nat := comp_bv64_add1 (x := k) (by omega)
                wp_unfold; refine ⟨hsPsc, hBackK okC (k + 1#64) _ (by omega)
                  ⟨stC, pscK.set k.toNat accC, binR, pscZK ++ [skZ], hwfC, hExt0C,
                   hExt2C, by omega, by omega, hokC01, by simp [hpscKL], hbinRL,
                   fun hokC1 => ?_, by unfold CompOpHeap; framecalc using hmPsc⟩⟩
                obtain ⟨hokR1, hdSk⟩ := hdAccC hokC1
                obtain ⟨hL', hD', hT'⟩ := comp_ps_append (by omega) hpscZKL
                  (BigIntListDenotes.mono hExtKC hdPscK) hdSk hpscTr hskTr
                refine ⟨by rw [hk1Nat]; exact hL', by rw [hk1Nat]; exact hD',
                  by rw [hk1Nat]; exact hT', fun j hj => ?_⟩
                rw [hk1Nat] at hj ⊢; rw [Nat.add_sub_cancel]
                exact BigInt.Denotes.mono hExtRC (hbinFull hokR1 j (by omega))
              · exact comp_op_sum_conv_wp Γ hAddOom hMulOom (Extra := Extra) hExM hmn56 hkLeMN
                  hokR01 hwfR hExt0R hExt12 hExt2R hExtKR hpsa1L hpsb1L hbinRL hpsaZL
                  hpsbZL hdPsa hdPsb hbinFull hmR
                  (fun okC rC accC stC mC h1 h2 h3 h4 h5 h6 h7 h8 =>
                    hJ okC rC accC mC ⟨stC, h1, h2, h3, h4, h5, h6, h7, h8⟩)
            · exact comp_op_sum_pascal_wp Γ hAddOom (Extra := Extra) hExM
                (binK0 := binK.set k.toNat 3#64)
                hk1 hkLeMN hokK1 hwfK hExt0K hExt2K (by simp [hbinKL])
                (fun j hj => by
                  rw [list_getD_lt (by simp [hbinKL]; omega),
                    List.getElem_set_ne (by omega : k.toNat ≠ j), ← list_getD_lt (by omega)]
                  exact hbinDen j (by omega))
                (by rw [list_getD_lt (by simp [hbinKL]; omega)]
                    simpa [comp_choose_self] using BigInt.Denotes.one stK)
                (by unfold CompOpHeap; framecalc using hmBk)
                (fun okR rEnd stR binR mR h1 h2 h3 h4 h5 h6 h7 h8 =>
                  hJ okR rEnd mR ⟨stR, binR, h1, h2, h3, h4, h5, h6, h7, h8⟩)
          · exact hJSum okK mK ⟨stK, pscK, binK, pscZK, hwfK, hExt0K, hokK01,
              hpscKL, hbinKL, fun h => absurd (hokK0.symm.trans h) (by decide), hmK⟩
        · rw [hmnNat] at hkGtMN; have hkEnd : k.toNat = mnN + 1 := by omega
          refine hJSum okK mK ⟨stK, pscK, binK, pscZK, hwfK, hExt0K, hokK01,
            hpscKL, hbinKL, fun h1 => ?_, hmK⟩
          obtain ⟨hL, hD, hT, _⟩ := hinvK h1
          rw [hkEnd, List.take_of_length_le (by omega)] at hD; rw [hkEnd] at hL hT
          exact ⟨hL, hD, hT⟩
      · have h1Nat : (1#64 : BitVec 64).toNat = 1 := rfl
        have hmnPos : 1 ≤ mnN := by rw [hmn]; exact Nat.mul_pos (by omega) (by omega)
        refine hJ 1#64 1#64 _ ⟨st3, psc0.set 0 p0H, bin0.set 0 3#64, [(mnN : Int)],
          hwf3, hExt03, hExt23, by decide, by rw [h1Nat]; omega, Or.inr rfl, by simp [hpsc0L],
          by simp [hbin0L], fun _ => ⟨rfl, ?_, fun r hr => ?_, fun r hr => ?_⟩,
          by unfold CompOpHeap; framecalc using hm3b⟩
        · rw [h1Nat, List.take_succ_eq_append_getElem (by simp [hpsc0L]),
            List.take_zero, List.nil_append, List.getElem_set_self]
          exact ⟨hp0Den, trivial⟩
        · rw [show r = 0 by rw [h1Nat] at hr; omega]
          change ((mnN : Int) : Rat) = qMatTrace (qMatOne sumM.rows)
          rw [hSumRows, comp_id_trace]; rfl
        · rw [show r = 0 by rw [h1Nat] at hr; omega]
          rw [list_getD_lt (by simp [hbin0L])]
          simpa [nat_choose_rec] using BigInt.Denotes.one st3

set_option maxHeartbeats 800000 in
theorem fmpz_poly_composed_op_monic_core_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    {ctx pool arena rz pa pb isMul : BitVec 64} {st : PoolState} {ar : ArenaState}
    {PA PB : FmpzPoly} {cap : Nat}
    {PAp PBp : PoolState → Mem 64 → Prop} {PRzPre : Mem 64 → Prop}
    {PRzPost : PoolState → FmpzPoly → Mem 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hPAm : ∀ {s1 s2 m'}, s1.Extends s2 → PAp s1 m' → PAp s2 m')
    (hPBm : ∀ {s1 s2 m'}, s1.Extends s2 → PBp s1 m' → PBp s2 m')
    (hPAr : ∀ {m' F}, (PAp st ⋆ F) m' → FmpzPolyReads st m' pa PA)
    (hPBr : ∀ {m' F}, (PBp st ⋆ F) m' → FmpzPolyReads st m' pb PB)
    (hRzS : ∀ {m' F}, (PRzPre ⋆ F) m' → (FmpzPolySlotCap rz cap ⋆ F) m')
    (hPsNaiveA : Γ.Has "fmpz_poly_power_sums_naive" (fmpzPolyPowerSumsNaivePSpec pa PA PAp))
    (hPsNaiveB : Γ.Has "fmpz_poly_power_sums_naive" (fmpzPolyPowerSumsNaivePSpec pb PB PBp))
    (hPsToPolyR : Γ.Has "fmpz_poly_power_sums_to_poly"
      (fmpzPolyPowerSumsToPolyPSpec rz PRzPre PRzPost))
    (hwf : st.Wf) (harWf : ar.Wf) (hPA2 : 2 ≤ PA.length) (hPB2 : 2 ≤ PB.length)
    (hPAlead : zPolyLead PA = 1) (hPBlead : zPolyLead PB = 1)
    (hmn56 : (PA.length - 1) * (PB.length - 1) < 2 ^ 56)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ PRzPre ⋆ PAp st ⋆ PBp st ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Rz : FmpzPoly, Rz.length = (PA.length - 1) * (PB.length - 1) + 1 →
        zPolyLead Rz = 1 →
        (Rz.map fun c : Int => (c : Rat)) =
          charpoly (if isMul = 0#64 then
            kroneckerSumSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
              (companionMatSpec (PB.map fun c : Int => (c : Rat)))
          else kroneckerProdSpec (companionMatSpec (PA.map fun c : Int => (c : Rat)))
              (companionMatSpec (PB.map fun c : Int => (c : Rat)))) →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ PRzPost st' Rz ⋆ PAp st' ⋆ PBp st' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ PRzPre ⋆ PAp st' ⋆ PBp st' ⋆ R) m' →
          Q (0#64, ()) m')) :
    Func.wp Γ fmpz_poly_composed_op_monic.body (ctx, rz, pa, pb, isMul, ()) m Q X := by
  let Extra : PoolState → Mem 64 → Prop := fun s => PRzPre ⋆ PAp s ⋆ PBp s ⋆ R
  have hExM : ∀ {s1 s2 m'}, s1.Extends s2 → Extra s1 m' → Extra s2 m' := by
    intro s1 s2 m' hE h
    have h1 := sep_mono (P' := PAp s2) (fun _ => hPAm hE)
      (by dsimp [Extra] at h; framecalc using h : (PAp s1 ⋆ _) m')
    have h2 := sep_mono (P' := PBp s2) (fun _ => hPBm hE)
      (by framecalc using h1 : (PBp s1 ⋆ _) m')
    dsimp [Extra]; framecalc using h2
  have hctx := flintPolyCtxPtrs_unpack
    (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨_, _, _, hnormA, _, hAle, hltA, _, _, hldLA, _, _⟩ :=
    hPAr (by framecalc using hctx : (PAp st ⋆ _) m)
  obtain ⟨_, _, _, hnormB, _, hBle, hltB, _, _, hldLB, _, _⟩ :=
    hPBr (by framecalc using hctx : (PBp st ⋆ _) m)
  have hANat : (BitVec.ofNat 64 PA.length).toNat = PA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 PB.length).toNat = PB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPAne : PA ≠ [] := by cases PA with | nil => simp at hPA2 | cons _ _ => simp
  have hPBne : PB ≠ [] := by cases PB with | nil => simp at hPB2 | cons _ _ => simp
  have hmonA : zPolyIsMonic PA := ⟨hnormA, hPAne, hPAlead⟩
  have hmonB : zPolyIsMonic PB := ⟨hnormB, hPBne, hPBlead⟩; let mN := PA.length - 1
  let nN := PB.length - 1; let mnN := mN * nN; have hmnN56 : mnN < 2 ^ 56 := hmn56
  have hmBv : BitVec.ofNat 64 PA.length - 1 = BitVec.ofNat 64 mN := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hANat]; change 1 ≤ PA.length; omega),
      hANat, show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hnBv : BitVec.ofNat 64 PB.length - 1 = BitVec.ofNat 64 nN := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBNat]; change 1 ≤ PB.length; omega),
      hBNat, show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hmnBv : BitVec.ofNat 64 mN * BitVec.ofNat 64 nN = BitVec.ofNat 64 mnN := by
    apply BitVec.eq_of_toNat_eq
    have hmn64 : mN < 2 ^ 64 ∧ nN < 2 ^ 64 := by omega
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmn64.1, Nat.mod_eq_of_lt hmn64.2,
      Nat.mod_eq_of_lt (show mN * nN < 2 ^ 64 by change mnN < 2 ^ 64; omega)]
  have hmnNat : (BitVec.ofNat 64 mnN).toNat = mnN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmnPos : 1 ≤ mnN := Nat.mul_pos (by omega) (by omega)
  obtain ⟨cRz, nRz, wsRz, hnRzLe, hwsRzLen, hltRz, hflatRz⟩ := fmpzPolySlotCap_unpack
    (hRzS (by framecalc using hctx : (PRzPre ⋆ _) m))
  have hcapNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldCap : loadVal m i64 (rz + 16#64) = some (BitVec.ofNat 64 cap) :=
    loadVal_cell64 (by framecalc using hflatRz)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hflatRz)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hflatRz)
  dsimp only [Func.wp, fmpz_poly_composed_op_monic, fmpz_poly_composed_op_monic_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 PA.length, hldLA, ?_⟩
  fbranch hbadA hokA
  · rw [hANat] at hbadA; change PA.length ≤ 1 at hbadA; omega
  refine ⟨BitVec.ofNat 64 PB.length, hldLB, ?_⟩
  fbranch hbadB hokB
  · rw [hBNat] at hbadB; change PB.length ≤ 1 at hbadB; omega
  refine ⟨BitVec.ofNat 64 PA.length, hldLA, BitVec.ofNat 64 PB.length, hldLB,
    BitVec.ofNat 64 cap, hldCap, ?_⟩
  rw [hmBv, hnBv, hmnBv]; fbranch hcapBad hcapOk
  · exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  · have hcapGe : mnN + 1 ≤ cap := by rw [hcapNat, hmnNat] at hcapOk; omega
    have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hctx; framecalc using hctx)
    have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
      (by framecalc using hctx : (FlintArenaAt arena ar ⋆ _) m)
    have h0Inv := compArenaFrameInv_init harWf
    let BaseR : Mem 64 → Prop := MemDom ar.retired ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Extra st
    have hmFrm0 : (FlintArenaAt arena ar.clearRetired ⋆ (MemDom (fun _ => False) ⋆ BaseR)) m := by
      rw [memDom_empty]; dsimp only [BaseR, Extra]; framecalc using hmFrm
    refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨ar.clearRetired, MemDom (fun _ => False) ⋆ BaseR, h0Inv.1, hmFrm0, ?_⟩
    dsimp only; intro psaP ma1 hR1; obtain ⟨hI1, hmA1⟩ := comp_arena_alloc_track h0Inv hR1
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨_, _, hI1.1, hmA1, ?_⟩
    dsimp only; intro psbP ma2 hR2; obtain ⟨hI2, hmA2⟩ := comp_arena_alloc_track hI1 hR2
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨_, _, hI2.1, hmA2, ?_⟩
    dsimp only; intro pscP ma3 hR3; obtain ⟨hI3, hmA3⟩ := comp_arena_alloc_track hI2 hR3
    let cA := companionMat (zPolyToQ PA)
    let cB := companionMat (zPolyToQ PB)
    let targetM := if isMul = 0#64 then kroneckerSum cA cB else kroneckerProd cA cB
    have hTargetSq : targetM.rows = targetM.cols := by dsimp [targetM]; split <;> rfl
    have hTargetRows : targetM.rows = mnN := by
      dsimp [targetM, cA, cB, kroneckerSum, kroneckerProd, companionMat, zPolyToQ, FmpqMat.ofFn]
      split <;> simp [mN, nN, mnN]
    have hTargetInt : qMatIsInt targetM := by
      dsimp [targetM]; split
      · exact qMatIsInt_kroneckerSum rfl rfl (qMatIsInt_companion (p := PA))
          (qMatIsInt_companion (p := PB))
      · exact qMatIsInt_kroneckerProd rfl rfl (qMatIsInt_companion (p := PA))
          (qMatIsInt_companion (p := PB))
    fjoin_vars (inv := fun binP mB =>
      ∃ (arB : ArenaState) (dB : BitVec 64 → Prop),
        CompArenaFrameInv ar arB dB ∧ (FlintArenaAt arena arB ⋆ (MemDom dB ⋆ BaseR)) mB ∧
        (psaP ≠ 0#64 → psbP ≠ 0#64 → pscP ≠ 0#64 → binP ≠ 0#64 →
          ∃ (psa0 psb0 psc0 : List (BitVec 64)) (dBin : BitVec 64 → Prop)
            (binPred : Mem 64 → Prop),
            psa0.length = mnN + 1 ∧ psb0.length = mnN + 1 ∧ psc0.length = mnN + 1 ∧
            CompArenaFrameInv ar arB
              (fun k => inRange psaP (8 * (mnN + 1)) k ∨ inRange psbP (8 * (mnN + 1)) k ∨
                inRange pscP (8 * (mnN + 1)) k ∨ dBin k) ∧
            (∀ m', binPred m' → MemDom dBin m') ∧
            (isMul = 0#64 → ∃ bin0 : List (BitVec 64), bin0.length = mnN + 1 ∧
              binPred = array64 binP bin0 ∧ dBin = inRange binP (8 * (mnN + 1))) ∧
            CompOpHeap ctx pool arena psaP psbP pscP st ar arB psa0 psb0 psc0
              binPred Extra mB))
    · rintro ⟨arB, dB, hInvB, hmB, hUnpack⟩
      have hRelNull : storeOk mB i64 (arena + 8#64) ∧
          Q (0#64, ()) (storeMem mB i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
        obtain ⟨hstTop, mFail⟩ := comp_arena_release_of_inv (arenaPtr := arena) (m := mB) hInvB
          (by dsimp only [BaseR] at hmB; framecalc using hmB)
        have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
          (arenaPtr := arena) (st := st) (ar := ar)
          (m := storeMem mB i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
          (by framecalc using mFail)
        exact ⟨hstTop, (hQ 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
          rfl (by framecalc using hctxF)⟩
      fjoin_vars (inv := fun ok mE =>
        storeOk mE i64 (arena + 8#64) ∧
        Q (ok, ()) (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
      · rintro ⟨hstTop, hQEnd⟩; wp_unfold; exact ⟨hstTop, hQEnd⟩
      · have hJExit := hJ
        fbranch hpaNe hpa0; rotate_left; · exact hJExit 0#64 mB hRelNull
        fbranch hpbNe hpb0; rotate_left; · exact hJExit 0#64 mB hRelNull
        fbranch hpcNe hpc0; rotate_left; · exact hJExit 0#64 mB hRelNull
        fbranch hbnNe hbn0; rotate_left; · exact hJExit 0#64 mB hRelNull
        obtain ⟨psa0, psb0, psc0, dBin, binPred0, hpsa0L, hpsb0L, hpsc0L, hInvF, hBinDom0,
          hSumBin0, hmArr⟩ := hUnpack hpaNe hpbNe hpcNe hbnNe
        have hExitFail : ∀ (stE : PoolState) (aE bE cE : List (BitVec 64))
            (bpE : Mem 64 → Prop) (mE : Mem 64), stE.Wf → st.Extends stE →
            aE.length = mnN + 1 → bE.length = mnN + 1 → cE.length = mnN + 1 →
            (∀ m', bpE m' → MemDom dBin m') →
            CompOpHeap ctx pool arena psaP psbP pscP stE ar arB aE bE cE
              bpE Extra mE →
            storeOk mE i64 (arena + 8#64) ∧
            Q (0#64, ()) (storeMem mE i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
          intro stE aE bE cE bpE mE hwfE hExtE hl1 hl2 hl3 hDomE hmE
          obtain ⟨hstTop, hmOut⟩ := comp_op_release (mnN := mnN) (mE := mE) (by omega) hInvF hl1 hl2
            hl3 hDomE (by unfold CompOpHeap at hmE; framecalc using hmE)
          exact ⟨hstTop, (hQ 0#64 stE _ (Or.inl rfl) hwfE hExtE).2 rfl
            (by framecalc using hmOut)⟩
        refine wp_call_spec hPsNaiveA ?_; dsimp only [vals, Arg.val]
        refine ⟨rfl, st, psa0, _, hwf, by rw [hmnNat, hpsa0L]; exact Nat.le_refl _, by omega,
          by have h := flintPolyCtxPtrs_unpack hmArr; dsimp only [Extra] at h; framecalc using h,
          ?_⟩
        dsimp only; intro rcA st1 psa1 m1 hrcA hwf1 hExt1 hpsa1L
        rw [hpsa0L] at hpsa1L; constructor
        · intro _ _ psaZ hpsaZL hdPsa hpsaVals hm1A
          fbranch hrcANz hrcA0; rotate_left; · exact absurd hrcA0 (by decide)
          rw [hmnNat] at hpsaZL hdPsa hpsaVals; rw [List.take_of_length_le (by omega)] at hdPsa
          have hm1AB := sep_mono (P' := PBp st1) (fun _ => hPBm hExt1)
            (by framecalc using hm1A : (PBp st ⋆ _) m1)
          refine wp_call_spec hPsNaiveB ?_; dsimp only [vals, Arg.val]
          refine ⟨rfl, st1, psb0, _, hwf1, by rw [hmnNat, hpsb0L]; exact Nat.le_refl _, by omega,
            by framecalc using hm1AB, ?_⟩
          dsimp only; intro rcB st2 psb1 m2 hrcB hwf2 hExt12 hpsb1L
          rw [hpsb0L] at hpsb1L; have hExt02 := PoolState.Extends.trans hExt1 hExt12
          constructor
          · intro _ _ psbZ hpsbZL hdPsb hpsbVals hm2B
            fbranch hrcBNz hrcB0; rotate_left; · exact absurd hrcB0 (by decide)
            rw [hmnNat] at hpsbZL hdPsb hpsbVals; rw [List.take_of_length_le (by omega)] at hdPsb
            have hm2A := sep_mono (P' := PAp st2) (fun _ => hPAm hExt12)
              (by framecalc using hm2B : (PAp st1 ⋆ _) m2)
            have hm2C : CompOpHeap ctx pool arena psaP psbP pscP st2 ar arB
                psa1 psb1 psc0 binPred0 Extra m2 := by
              have h := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := st2) (ar := arB) (m := m2) (by framecalc using hm2A)
              unfold CompOpHeap; dsimp only [Extra]; framecalc using h
            fjoin_vars (inv := fun okB mB2 =>
              ∃ (stB : PoolState) (pscB : List (BitVec 64)) (pscZB : List Int)
                (bpB : Mem 64 → Prop),
                stB.Wf ∧ st.Extends stB ∧ (okB = 0#64 ∨ okB = 1#64) ∧ pscB.length = mnN + 1 ∧
                (∀ m', bpB m' → MemDom dBin m') ∧
                (okB = 1#64 → pscZB.length = mnN + 1 ∧ BigIntListDenotes stB pscB pscZB ∧
                  ∀ r, r < mnN + 1 → (pscZB.getD r 0 : Rat) = qMatTrace (qMatPow targetM r)) ∧
                CompOpHeap ctx pool arena psaP psbP pscP stB ar arB psa1 psb1 pscB
                  bpB Extra mB2)
            · rintro ⟨stB, pscB, pscZB, bpB, hwfB, hExt0B, hokB01, hpscBL, hDomB, hinvB, hmB2⟩
              fjoin_vars (inv := fun okF mF =>
                storeOk mF i64 (arena + 8#64) ∧
                Q (okF, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
              · intro hEnd; exact hJExit okF mF hEnd
              · fbranch hokBNz hokB0
                · have hokB1 : okB = 1#64 := hokB01.resolve_left hokBNz
                  obtain ⟨hpscZBL, hdPscB, hpscTr⟩ := hinvB hokB1
                  have hctxB := flintPolyCtxPtrs_unpack hmB2
                  refine wp_call_spec hPsToPolyR ?_; dsimp only [vals, Arg.val]
                  refine ⟨rfl, stB, pscB, pscZB, _, hwfB, by rw [hmnNat]; exact hmnPos,
                    by rw [hmnNat, hpscBL]; exact Nat.le_refl _, by omega,
                    by rw [hmnNat]; exact hpscZBL,
                    by rw [hmnNat, List.take_of_length_le (by omega)]; exact hdPscB,
                    by dsimp only [Extra] at hctxB; framecalc using hctxB, ?_⟩
                  dsimp only; intro rcF stF mF hrcF hwfF hExtBF
                  have hExt0F := PoolState.Extends.trans hExt0B hExtBF; constructor
                  · intro _ Rz hRzL hRzLead hRzRec hmF1
                    rw [hmnNat] at hRzL hRzLead hRzRec
                    have hRzCp : (Rz.map fun c : Int => (c : Rat)) = charpoly targetM :=
                      powerSumsToPoly_eq_charpoly hTargetSq hTargetInt
                        (by rw [hTargetRows]; exact hmnPos)
                        (fun r hr => by rw [hTargetRows] at hr; exact hpscTr r (by omega))
                        (by rw [hTargetRows]; exact hRzL)
                        (by rw [hTargetRows]; exact hRzLead)
                        (fun r hr1 hr2 => by
                          rw [hTargetRows] at hr2 ⊢
                          simpa [zPolyIntSumSpec_eq_intSum] using hRzRec r hr1 hr2)
                    have hmF1A := sep_mono (P' := PAp stF) (fun _ => hPAm hExtBF)
                      (by framecalc using hmF1 : (PAp stB ⋆ _) mF)
                    have hmF1B := sep_mono (P' := PBp stF) (fun _ => hPBm hExtBF)
                      (by framecalc using hmF1A : (PBp stB ⋆ _) mF)
                    have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                      (arenaPtr := arena) (st := stF) (ar := arB) (m := mF)
                      (by framecalc using hmF1B)
                    obtain ⟨hstTop, hmOut⟩ := comp_op_release (mnN := mnN) (mE := mF) (by omega)
                      hInvF hpsa1L hpsb1L hpscBL hDomB (by framecalc using hctxF)
                    exact hJ 1#64 mF ⟨hstTop, (hQ 1#64 stF _ (Or.inr rfl) hwfF hExt0F).1 rfl Rz
                      hRzL (comp_rz_lead_of_len hRzL hRzLead)
                      (by simpa [targetM, cA, cB, zPolyToQ, companionMatSpec_eq,
                        kroneckerSumSpec_eq, kroneckerProdSpec_eq] using hRzCp)
                      (by framecalc using hmOut)⟩
                  · intro _ hmF0
                    have hmF0A := sep_mono (P' := PAp stF) (fun _ => hPAm hExtBF)
                      (by framecalc using hmF0 : (PAp stB ⋆ _) mF)
                    have hmF0B := sep_mono (P' := PBp stF) (fun _ => hPBm hExtBF)
                      (by framecalc using hmF0A : (PBp stB ⋆ _) mF)
                    have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                      (arenaPtr := arena) (st := stF) (ar := arB) (m := mF)
                      (by framecalc using hmF0B)
                    exact hJ 0#64 mF (hExitFail stF psa1 psb1 pscB bpB mF hwfF hExt0F
                      hpsa1L hpsb1L hpscBL hDomB
                      (by unfold CompOpHeap; dsimp only [Extra]; framecalc using hctxF))
                · exact hJ okB mB2 (by
                    rw [hokB0]; exact hExitFail stB psa1 psb1 pscB bpB mB2 hwfB hExt0B
                      hpsa1L hpsb1L hpscBL hDomB hmB2)
            · have hJAfterBr := hJ
              fbranch hIsProd hIsSum
              · refine comp_op_prod_wp Γ hMulOom (Extra := Extra) hExM hmonA hmonB hPA2 hPB2 rfl
                  hmnN56 hmnNat hwf2 hExt02 hExt12 hpsa1L hpsb1L hpsc0L hpsaZL hpsbZL hdPsa hdPsb
                  hpsaVals hpsbVals hm2C ?_
                intro okB stB pscB pscZB mB2 hwfB hExt0B hokB01 hpscBL hinvB hmB2
                refine hJAfterBr okB mB2 ⟨stB, pscB, pscZB, binPred0, hwfB, hExt0B, hokB01,
                  hpscBL, hBinDom0, fun h1 => ?_, hmB2⟩
                obtain ⟨hL, hD, hT⟩ := hinvB h1
                refine ⟨hL, hD, fun r hr => ?_⟩
                dsimp only [targetM]
                simp only [show isMul ≠ 0#64 from hIsProd, ↓reduceIte]; exact hT r hr
              · obtain ⟨bin0, hbin0L, hbpEq, hdBinEq⟩ := hSumBin0 hIsSum
                subst hbpEq; subst hdBinEq
                refine comp_op_sum_wp Γ hFromOom hAddOom hMulOom (Extra := Extra) hExM hmonA hmonB
                  hPA2 hPB2 rfl hmnN56 hmnNat hwf2 hExt02 hExt12 hpsa1L hpsb1L hpsc0L hbin0L hpsaZL
                  hpsbZL hdPsa hdPsb hpsaVals hpsbVals hm2C ?_
                intro okS stS pscS binS pscZS mS hwfS hExt0S hokS01 hpscSL hbinSL hinvS hmS
                refine hJAfterBr okS mS ⟨stS, pscS, pscZS, array64 binP binS, hwfS, hExt0S,
                  hokS01, hpscSL, fun _ h => by
                    have := region_to_memDom (by omega) (array64_to_region (by omega) h)
                    rwa [hbinSL] at this, fun h1 => ?_, hmS⟩
                obtain ⟨hL, hD, hT⟩ := hinvS h1
                refine ⟨hL, hD, fun r hr => ?_⟩
                dsimp only [targetM]
                simp only [show isMul = 0#64 from hIsSum, ↓reduceIte]; exact hT r hr
          · intro _ hm2
            fbranch hrcBNz hrcB0
            · exact absurd rfl hrcBNz
            · have hm2A := sep_mono (P' := PAp st2) (fun _ => hPAm hExt12)
                (by framecalc using hm2 : (PAp st1 ⋆ _) m2)
              have hctx2 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := st2) (ar := arB) (m := m2) (by framecalc using hm2A)
              exact hJExit 0#64 m2 (hExitFail st2 psa1 psb1 psc0 binPred0 m2 hwf2 hExt02
                hpsa1L hpsb1L hpsc0L hBinDom0
                (by unfold CompOpHeap; dsimp only [Extra]; framecalc using hctx2))
        · intro _ hm1
          fbranch hrcANz hrcA0
          · exact absurd rfl hrcANz
          · have hm1B := sep_mono (P' := PBp st1) (fun _ => hPBm hExt1)
              (by framecalc using hm1 : (PBp st ⋆ _) m1)
            have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
              (arenaPtr := arena) (st := st1) (ar := arB) (m := m1) (by framecalc using hm1B)
            exact hJExit 0#64 m1 (hExitFail st1 psa1 psb0 psc0 binPred0 m1 hwf1 hExt1
              hpsa1L hpsb0L hpsc0L hBinDom0
              (by unfold CompOpHeap; dsimp only [Extra]; framecalc using hctx1))
    · fbranch hIsSum hIsProd
      · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨_, _, hI3.1, hmA3, ?_⟩
        dsimp only; intro binP ma4 hR4; obtain ⟨hI4, hmA4⟩ := comp_arena_alloc_track hI3 hR4
        refine hJ binP ma4 ⟨_, _, hI4, hmA4, fun hpaNe hpbNe hpcNe hbnNe => ?_⟩
        have hpaEq : psaP = _ := match hR1 with | Or.inl h => absurd h.1 hpaNe | Or.inr h => h.1
        have hpbEq : psbP = _ := match hR2 with | Or.inl h => absurd h.1 hpbNe | Or.inr h => h.1
        have hpcEq : pscP = _ := match hR3 with | Or.inl h => absurd h.1 hpcNe | Or.inr h => h.1
        have hbnEq : binP = _ := match hR4 with | Or.inl h => absurd h.1 hbnNe | Or.inr h => h.1
        have hsz := comp_sz_8n1 (n := mnN) (by omega)
        simp only [hpaNe, hpbNe, hpcNe, hbnNe, hsz, ↓reduceIte]
          at hI4 hmA4 hpbEq hpcEq hbnEq ⊢
        obtain ⟨psa0, psb0, psc0, bin0, hpsa0L, hpsb0L, hpsc0L, hbin0L, hInvF, hm4⟩ :=
          comp_op_unpack_4allocs (mnN := mnN) (by omega) hI4 hpaEq hpbEq hpcEq hbnEq
            (fun _ => by grind) hmA4
        exact ⟨psa0, psb0, psc0, inRange binP (8 * (mnN + 1)), array64 binP bin0,
          hpsa0L, hpsb0L, hpsc0L, hInvF,
          fun _ h => by have := region_to_memDom (by omega) (array64_to_region (by omega) h)
                        rwa [hbin0L] at this,
          fun _ => ⟨bin0, hbin0L, rfl, rfl⟩, hm4⟩
      · refine hJ psaP ma3 ⟨_, _, hI3, hmA3, fun hpaNe hpbNe hpcNe _ => ?_⟩
        have hpaEq : psaP = _ := match hR1 with | Or.inl h => absurd h.1 hpaNe | Or.inr h => h.1
        have hpbEq : psbP = _ := match hR2 with | Or.inl h => absurd h.1 hpbNe | Or.inr h => h.1
        have hpcEq : pscP = _ := match hR3 with | Or.inl h => absurd h.1 hpcNe | Or.inr h => h.1
        have hsz := comp_sz_8n1 (n := mnN) (by omega)
        simp only [hpaNe, hpbNe, hpcNe, hsz, ↓reduceIte] at hI3 hmA3 hpbEq hpcEq ⊢
        obtain ⟨psa0, psb0, psc0, hpsa0L, hpsb0L, hpsc0L, hInvF, hm3⟩ :=
          comp_op_unpack_3allocs (mnN := mnN) (by omega) hI3 hpaEq hpbEq hpcEq
            (fun _ => by grind) hmA3
        exact ⟨psa0, psb0, psc0, fun _ => False, emp, hpsa0L, hpsb0L, hpsc0L, hInvF,
          fun _ h => by rwa [memDom_empty], fun h0 => absurd h0 hIsProd, hm3⟩

/-- `fmpz_poly_composed_op_monic(ctx, rz, pa, pb, is_mul) -> {0, 1}`: exact Newton–Girard
composed sum (`is_mul = 0`) or composed product (`is_mul ≠ 0`) of monic integer polynomials
`PA, PB`, reclaiming all scratch (`ar' = ar`). -/
theorem fmpz_poly_composed_op_monic_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPsNaive : Γ.Has "fmpz_poly_power_sums_naive" fmpzPolyPowerSumsNaiveSpec)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec) (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hPsToPoly : Γ.Has "fmpz_poly_power_sums_to_poly" fmpzPolyPowerSumsToPolySpec) :
    ∀ xs m Q X, fmpzPolyComposedOpMonicSpec xs m Q X →
      Func.wp Γ fmpz_poly_composed_op_monic.body xs m Q X := by
  rintro ⟨ctx, rz, pa, pb, isMul, ⟨⟩⟩ m Q X
    ⟨st, ar, PA, PB, cap, R, hwf, harWf, hPA2, hPB2, hPAlead, hPBlead, hmn56, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hptrs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar) (m := m) (by framecalc using hctx)
  refine fmpz_poly_composed_op_monic_core_wp Γ hAlloc hFromOom hAddOom hMulOom
    (PAp := fun s => FmpzPolyAt s pa PA) (PBp := fun s => FmpzPolyAt s pb PB)
    (PRzPre := FmpzPolySlotCap rz cap) (PRzPost := fun s Rz => FmpzPolyAtCap s rz Rz cap)
    (fun hE h => FmpzPolyAt.mono hE h) (fun hE h => FmpzPolyAt.mono hE h)
    (fun h => fmpzPolyAt_reads h) (fun h => fmpzPolyAt_reads h) (fun h => h)
    (fun xs m0 P0 E0 ⟨heq, s0, psWs, F, h0, h1, h2, hm0, hP⟩ =>
      hPsNaive xs m0 P0 E0 ⟨s0, PA, psWs, F, h0, h1, h2, heq ▸ hm0, fun rc s1 ps1 m1 hr hw he hl =>
        ⟨fun h1' hM psZ hL hD hV hm1 =>
           (hP rc s1 ps1 m1 hr hw he hl).1 h1' hM psZ hL hD hV (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 ps1 m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun xs m0 P0 E0 ⟨heq, s0, psWs, F, h0, h1, h2, hm0, hP⟩ =>
      hPsNaive xs m0 P0 E0 ⟨s0, PB, psWs, F, h0, h1, h2, heq ▸ hm0, fun rc s1 ps1 m1 hr hw he hl =>
        ⟨fun h1' hM psZ hL hD hV hm1 =>
           (hP rc s1 ps1 m1 hr hw he hl).1 h1' hM psZ hL hD hV (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 ps1 m1 hr hw he hl).2 h0' (heq ▸ hm1)⟩⟩)
    (fun xs m0 P0 E0 ⟨heq, s0, psHs, psZs, F, h0, h1, h2, h3, h4, h5, hm0, hP⟩ =>
      hPsToPoly xs m0 P0 E0 ⟨s0, psHs, psZs, cap, F, h0, h1, h2, h3, h4, h5, heq ▸ hm0,
        fun rc s1 m1 hr hw he =>
        ⟨fun h1' Out hL hD hR hm1 => (hP rc s1 m1 hr hw he).1 h1' Out hL hD hR (heq ▸ hm1),
         fun h0' hm1 => (hP rc s1 m1 hr hw he).2 h0' (heq ▸ hm1)⟩⟩)
    hwf harWf hPA2 hPB2 hPAlead hPBlead hmn56 (by framecalc using hptrs)
    (fun rc st' m' hrc hwf' hExt => ⟨fun h1 Rz hL hLd hCp hm' => ?_, fun h0 hm' => ?_⟩)
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ _) m')
    exact (hQ rc st' m' hrc hwf' hExt).1 h1 Rz hL hLd hCp (by framecalc using h1')
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ _) m')
    exact (hQ rc st' m' hrc hwf' hExt).2 h0 (by framecalc using h1')
#assert_std3 fmpz_poly_composed_pow_monic_wp
#assert_std3 fmpz_poly_composed_op_monic_wp
end
end LeanQbe.T.Examples.Flint.Proofs
