/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyXgcdBase
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeFmpqPolyBase
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeFmpqPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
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
# `CaDeps` Bridges for FLINT `fmpq_poly` (`invmod` & Complete Re-Exports)

Publicly re-exports all `11` `CaDeps` bridges from `CaDepsBridgeFmpqPolyBase` (`canonicalise`,
`zero`, `one`, `equal`, `set`, `make_monic`, `neg`, `add`, `sub`, `mul`) and
`CaDepsBridgeFmpqPolyDiv` (`rem`), discharges `fmpq_poly_xgcd` (`Reads` for `invmod`) and
`fmpq_poly_invmod` (`res ≠ 0#64`), and verifies `#assert_std3` on all `12` deliverables.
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
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 1. `fmpq_poly_xgcd` (`Reads` for `invmod`) & `fmpq_poly_invmod` (`CaDeps`) -/

@[expose] public section

/-- Specialized `fmpq_poly_xgcd(ctx, g, s, 0, a, b)` contract for `fmpq_poly_invmod`:
nonzero `A, B` read via `FmpqPolyReads`, non-null pre-sized `g, s`, `t = 0`, zero realloc. -/
def fmpqPolyXgcdInvmodReadsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, g, s, t, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (allocG allocS : Nat) (dG dS : BitVec 64 → Prop) (R : Mem 64 → Prop),
      t = 0#64 ∧ g ≠ 0#64 ∧ s ≠ 0#64 ∧ st.Wf ∧ ar.Wf ∧ A ≠ [] ∧ B ≠ [] ∧
      min A.length B.length ≤ allocG ∧ B.length + 1 ≤ allocS ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
       WithDom (FmpqPolySlotCap s allocS) dS ⋆
       (fun mR => FmpqPolyReads st mR a A ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
           WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
           WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m')

end

private theorem ca_invmod_deg0_vacuous {B : FmpqPoly} (hBn : qPolyIsNormal B) (hB1 : B.length = 1)
    (z : CComplex) (hz : evalQPolyC B z = (0, 0)) : False := by
  cases B with
  | nil => simp at hB1
  | cons c rest =>
    cases rest with
    | cons _ _ => simp at hB1
    | nil =>
      have hcNz : c ≠ 0 := by have := qPolyIsNormal_last_ne_zero hBn (by simp); simpa using this
      rw [evalQPolyC_eq, evalQPolyComplex_singleton] at hz
      have h0 : CReal.ofRat c = 0 := congrArg Prod.fst hz
      exact hcNz ((CReal.ofRat_inj (p := c) (q := 0)).mp (by simpa [CReal.ofRat_zero] using h0))

private theorem ca_invmod_eval_mul_one {A B S T Qp Inv : FmpqPoly} (hBn : qPolyIsNormal B)
    (hxgcd : qPolyXgcdSpec qPolyOne S T A B) (hdiv : qPolyDivremSpec Qp Inv S B) :
    ∀ z : CComplex, evalQPolyC B z = (0, 0) →
      CComplex.cMul (evalQPolyC A z) (evalQPolyC Inv z) = (1, 0) := by
  intro z hzB; rcases hxgcd with ⟨_, _, _, hbez⟩; rcases hdiv with ⟨_, _, _, _, hS⟩
  have h1 := congrArg (fun p => evalQPolyComplex p z) hbez
  have h2 := congrArg (fun p => evalQPolyComplex p z) hS
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_one] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul, ← hBn] at h2
  rw [evalQPolyC_eq] at hzB; rw [evalQPolyC_eq, evalQPolyC_eq, cMul_eq]
  change (evalQPolyComplex A z) * (evalQPolyComplex Inv z) = (1 : CComplex)
  have hz0 : evalQPolyComplex B z = (0 : CComplex) := hzB; rw [hz0] at h1 h2; grind

private theorem ca_invmod_g_is_one {csG : FmpzPoly} {denG : Nat} {G : FmpqPoly}
    (hlen : csG.length = 1) (hc0 : csG.getD 0 0 = 1) (hd1 : (denG : Int) = 1)
    (hG : G = qPolyOfZPoly csG denG) : G = qPolyOne := by
  cases csG with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.getD_cons_zero] at hc0; have hdN : denG = 1 := by omega
      rw [hG, hc0, hdN]; unfold qPolyOne qPolyOfZPoly
      simp only [List.map_cons, List.map_nil, qPolyNormalise]
      have h1 : ((1 : Int) : Rat) / ((1 : Nat) : Rat) = 1 := by grind
      rw [h1]; simp

private theorem ca_alloc_temp_chain_step {arena p : BitVec 64} {ar0 arK arN : ArenaState}
    {cap : Nat} {Pacc : Mem 64 → Prop} {dAcc : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (harNWf : arN.Wf) (hExt0K : ar0.clearRetired.Extends arK) (hExtKN : arK.Extends arN)
    (hcov : ∀ k, (dAcc k ∨ arK.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k)
    (hToDom : ∀ {R' : Mem 64 → Prop} {m' : Mem 64}, (Pacc ⋆ R') m' → (MemDom dAcc ⋆ R') m')
    (hRes : (p = 0#64 ∧ arK.Conserves arN (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arena arN ⋆ (Pacc ⋆ R)) m) ∨
      (p = arK.bufPtr + BitVec.ofNat 64 arK.top ∧ p ≠ 0#64 ∧
        arN = arK.bump (32 + 8 * cap) ∧
        (FlintArenaAt arena arN ⋆
         WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ (Pacc ⋆ R)) m)) :
    ∃ (dP : BitVec 64 → Prop),
      ar0.clearRetired.Extends arN ∧
      (∀ k, ((dAcc k ∨ dP k) ∨ arN.retired k) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k) ∧
      (∀ {R' : Mem 64 → Prop} {m' : Mem 64},
        (((if p = 0#64 then emp else WithDom (FmpqPolySlotCap p cap) dP) ⋆ Pacc) ⋆ R') m' →
        (MemDom (fun k => dAcc k ∨ dP k) ⋆ R') m') ∧
      (p ≠ 0#64 → dP = inRange p (32 + 8 * cap)) ∧
      (FlintArenaAt arena arN ⋆
       (((if p = 0#64 then emp else WithDom (FmpqPolySlotCap p cap) dP) ⋆ Pacc) ⋆ R)) m := by
  have hExt0N := ArenaState.Extends.trans hExt0K hExtKN
  rcases hRes with ⟨rfl, hConsN, hmN⟩ | ⟨hpEq, hpNe, hEqN, hmN⟩
  · refine ⟨fun _ => False, hExt0N, fun k => ?_, fun {R'} {m'} hm' => ?_,
      fun h => absurd rfl h, by simp only [↓reduceIte]; framecalc using hmN⟩
    · have h1 := hcov k
      have h2 : (arN.retired k ↔ arK.retired k ∨ arK.Delta arN k) := by
        simpa [ArenaState.Conserves] using hConsN k
      have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
      grind
    · simp only [↓reduceIte] at hm'
      rw [memDom_congr (fun k => Iff.of_eq (or_false (dAcc k)))]
      exact hToDom (by framecalc using hm')
  · refine ⟨inRange p (32 + 8 * cap), hExt0N, fun k => ?_, fun {R'} {m'} hm' => ?_,
      fun _ => rfl, by simp only [hpNe, ↓reduceIte]; framecalc using hmN⟩
    · have h1 := hcov k
      have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
      have hret : arN.retired k ↔ arK.retired k := by rw [hEqN]; rfl
      have hdk : arK.Delta arN k ↔ inRange p (32 + 8 * cap) k := by
        rw [hEqN, hpEq]; simp [ArenaState.Delta, ArenaState.bump]
      grind
    · simp only [hpNe, ↓reduceIte] at hm'
      have h1 := withDom_toMemDom (by
        framecalc using hm' : (WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ _) m')
      have h2 := hToDom (by framecalc using h1 : (Pacc ⋆ _) m')
      have h3 := memDom_merge
        (by framecalc using h2 : (MemDom dAcc ⋆ MemDom (inRange p (32 + 8 * cap)) ⋆ _) m')
      framecalc using h3

private theorem ca_xgcd_set_den_to_lc {st : PoolState} {p : BitVec 64} {R0 : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hR0ne : R0 ≠ []) (hm : (WithDom (FmpqPolyAtCap st p R0 alloc) dP ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr lcNumH lcDenH : BitVec 64),
      0 < den ∧ zPolyIsNormal cs ∧ cs ≠ [] ∧ R0 = qPolyOfZPoly cs den ∧
      cs.getD (cs.length - 1) 0 ≠ 0 ∧ BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) ∧
      BigInt.Denotes st lcDenH (den : Int) ∧
      ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) = (1 : Rat) / qPolyLead R0 ∧
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (cs.getD (cs.length - 1) 0 : Rat)) =
        qPolyMakeMonic R0 ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) ∧
      loadVal m i64 (cPtr + (BitVec.ofNat 64 cs.length - 1) * 8#64) = some lcNumH ∧
      loadVal m i64 (p + 8#64) = some lcDenH ∧ storeOk m i64 (p + 8#64) ∧
      (WithDom (FmpqPolyRawAtCap st p cs (cs.getD (cs.length - 1) 0) alloc) dP ⋆ R)
        (storeMem m i64 (p + 8#64) lcNumH) := by
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, _, _, hP, _, hlen, hal, hlt, hdenL, hdd,
    hdP, hflat⟩ := fmpqPolyAtCap_withDom_unpack hm
  have hcsNe : cs ≠ [] := fun h => hR0ne (by rw [hP, h]; rfl)
  have hcsPos : 1 ≤ cs.length := by cases cs with | nil => exact absurd rfl hcsNe | cons _ _ => simp
  have hlenNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm1Nat : (BitVec.ofNat 64 cs.length - 1).toNat = cs.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlenNat]; change 1 ≤ cs.length; omega),
      hlenNat]; rfl
  have hm1Lt : (BitVec.ofNat 64 cs.length - 1).toNat < (hs ++ tail).length := by
    rw [hm1Nat, List.length_append, hlen]; omega
  let lcNumH := (hs ++ tail)[(BitVec.ofNat 64 cs.length - 1).toNat]'hm1Lt
  have hlcDen : BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) := by
    dsimp only [lcNumH]; rw [List.getElem_append_left (by omega), list_getD_lt (by omega)]
    have h1 := BigIntListDenotes.getElem hdenL (cs.length - 1) (by omega) (by omega)
    have h2 : hs[(BitVec.ofNat 64 cs.length - 1).toNat]'(by omega) =
        hs[cs.length - 1]'(by omega) := by congr 1
    rw [h2]; exact h1
  have hlcNz : cs.getD (cs.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hn hcsNe
  have hinvEq : ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) =
      (1 : Rat) / qPolyLead R0 := by
    have hR0n : qPolyIsNormal R0 := by rw [hP]; exact qPolyOfZPoly_isNormal cs den
    rw [qPolyLead_eq_getD hR0n hR0ne, hP, qPolyOfZPoly_length hn hdp, qPolyOfZPoly_getD]
    have hdaR : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hlcR : (cs.getD (cs.length - 1) 0 : Rat) ≠ 0 := rat_intCast_ne_zero hlcNz
    rw [rat_intCast_natCast]; grind
  obtain ⟨hstD, hm1⟩ := store_cell64 lcNumH
    (by framecalc using hflat : (cell64 (p + 8#64) hd ⋆ _) m)
  exact ⟨cs, den, cPtr, lcNumH, hd, hdp, hn, hcsNe, hP, hlcNz, hlcDen, hdd, hinvEq,
    by rw [hP]; exact (fmpq_poly_make_monic_raw hdp hn hcsNe).2,
    loadVal_cell64 (by framecalc using hflat), loadVal_cell64 (by framecalc using hflat),
    qp_array64_load_idx hm1Lt (by framecalc using hflat),
    loadVal_cell64 (by framecalc using hflat), hstD,
    fmpqPolyRawAtCap_withDom_pack hlcNz hlen hal hlt hdenL hlcDen hdP (by framecalc using hm1)⟩

private theorem ca_xgcd_set_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena dst src : Val i64} {kOk kFail : Expr Val Cont [i64]}
    {st : PoolState} {ar : ArenaState} {P : FmpqPoly} {alD alS : Nat}
    {dD dS : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (har : ar.Wf) (hle : P.length ≤ alD)
    (hm : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap dst alD) dD ⋆
      WithDom (FmpqPolyAtCap st src P alS) dS ⋆ R) m)
    (hOk : ∀ m1, (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyAtCap st dst P alD) dD ⋆
      WithDom (FmpqPolyAtCap st src P alS) dS ⋆ R) m1 → wp Γ Q X kOk m1)
    (hFail : ∀ m1, (FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap dst alD) dD ⋆
      WithDom (FmpqPolyAtCap st src P alS) dS ⋆ R) m1 → wp Γ Q X kFail m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
      (Arg.var arena, Arg.var dst, Arg.var src, ()) fun pr =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr.fst, Arg.imm 0, ()))
        fun pz => Expr.jnz (Arg.var pz.fst) kFail kOk) m := by
  have hne : dst ≠ src := qp_xgcd_slot_at_ne (m := m) (by framecalc using hm)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, P, alD, alS, dD, dS, R, hwf, har, ?_, ?_⟩
  · unfold FmpqPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm
  dsimp only; intro _ ar1 al1 d1 m1 _ _ _ _ hNoR
  obtain ⟨h1, h2, h3⟩ := hNoR hle; rw [h1, h2, h3]
  constructor
  · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
    exact hOk m1 (by framecalc using hm1)
  · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
    exact hFail m1 (by framecalc using hm1)

private noncomputable abbrev caXgcdPostExpr (pool arena savedTop g s r0 s0 t0 : Val i64) :
    Expr Val Cont [i64] :=
  let setIf (dst src : Val i64) (J : Cont [i64]) (okV : Arg Val i64) :=
    caCmp CmpOp.ne (Arg.var dst) (Arg.imm 0) fun p0 =>
    Expr.jnz (Arg.var p0)
      (caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var dst, Arg.var src, ())
        (Expr.jump J (Arg.imm 0, ())) (Expr.jump J (okV, ())))
      (Expr.jump J (okV, ()))
  Expr.load i64 (Arg.var r0) fun cR0 =>
  caLdOff r0 16 fun lenR0 =>
  caOp2 (OpCode.sub i64) (Arg.var lenR0) (Arg.imm 1) fun pm1 =>
  caLdIdx cR0 pm1 fun lcNum =>
  caLdOff r0 8 fun lcDen =>
  caStOff lcNum r0 8
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop) Blocks.nil)
      fun Jf =>
     caCallZ [i64, i64] "fmpq_poly_canonicalise" (Arg.var pool, Arg.var r0, ())
       (Expr.jump Jf.fst ())
       (caCallZ [i64, i64, i64, i64] "fmpq_poly_scale_frac"
          (Arg.var pool, Arg.var s0, Arg.var lcDen, Arg.var lcNum, ()) (Expr.jump Jf.fst ())
          (caCallZ [i64, i64, i64, i64] "fmpq_poly_scale_frac"
             (Arg.var pool, Arg.var t0, Arg.var lcDen, Arg.var lcNum, ()) (Expr.jump Jf.fst ())
             (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pk1 =>
                Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pk2 =>
                  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pk3 =>
                    caStOff savedTop arena 8 (Expr.ret (Arg.var pk3.fst, ()))) Blocks.nil) fun J3 =>
                  caCmp CmpOp.ne (Arg.var pk2.fst) (Arg.imm 0) fun pok2 =>
                  Expr.jnz (Arg.var pok2) (setIf 0#64 t0 J3.fst (Arg.var pk2.fst))
                    (Expr.jump J3.fst (Arg.var pk2.fst, ()))) Blocks.nil) fun J2 =>
                caCmp CmpOp.ne (Arg.var pk1.fst) (Arg.imm 0) fun pok1 =>
                Expr.jnz (Arg.var pok1) (setIf s s0 J2.fst (Arg.var pk1.fst))
                  (Expr.jump J2.fst (Arg.var pk1.fst, ()))) Blocks.nil) fun J1 =>
              setIf g r0 J1.fst (Arg.imm 1)))))

private theorem ca_xgcd_post_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {ctx pool arena g s r0 s0 t0 : Val i64} {st stL : PoolState} {ar arT : ArenaState}
    {A B R0 S0 T0 : FmpqPoly} {allocG allocS cap : Nat}
    {dG dS dR0 dS0 dT0 dRest : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR ml : Mem 64}
    (hgNe : g ≠ 0#64) (hsNe : s ≠ 0#64) (hRmR : R mR)
    (hwfL : stL.Wf) (hExt0L : st.Extends stL) (harT : arT.Wf)
    (hExtFT : ar.clearRetired.Extends arT)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) ∨ arT.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arT.top - ar.top) k)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hR0 : qPolyIsNormal R0) (hR0ne : R0 ≠ []) (hS0 : qPolyIsNormal S0)
    (hbez : qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0)
    (hcd : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ qPolyDivides d R0)
    (hS0le : S0.length ≤ B.length + 1) (hFitG : min A.length B.length ≤ allocG)
    (hFitS : B.length + 1 ≤ allocS)
    (hml : (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆
      WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
               WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆
      WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
               Eq mR) ml)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
         WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (caXgcdPostExpr pool arena (BitVec.ofNat 64 ar.top) g s r0 s0 t0) ml := by
  have hRel : ∀ {stF : PoolState} {Pg Ps : Mem 64 → Prop} {mF : Mem 64},
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       FlintArenaAt arena arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆ Pg ⋆ Ps ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
                WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ Eq mR) mF →
      storeOk mF i64 (arena + 8#64) ∧
      (CaPolyCtxPtrs ctx pool arena stF ar ⋆ Pg ⋆ Ps ⋆ R)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
    intro stF Pg Ps mF hmF
    have h0 := ca_slots2_memDom
      (by framecalc using hmF : (WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
                                          WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ _) mF)
    have h1 := withDom_toMemDom (by framecalc using h0 : (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
      _) mF)
    have hm1 := memDom_merge
      (by framecalc using h1 : (MemDom (fun k => dS0 k ∨ dT0 k) ⋆ MemDom dRest ⋆ _) mF)
    have hm2 := memDom_merge (by framecalc using hm1 : (MemDom dR0 ⋆ MemDom _ ⋆ _) mF)
    have hEq : (fun k => dR0 k ∨ (dS0 k ∨ dT0 k) ∨ dRest k) =
        (fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) := funext fun _ => propext (by grind)
    rw [hEq] at hm2
    obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := arT)
      (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mF) harT
      hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (by framecalc using hm2)
    have hC : (CaPolyCtxPtrs ctx pool arena stF ar ⋆ Pg ⋆ Ps ⋆ Eq mR)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      unfold CaPolyCtxPtrs; framecalc using hmRel
    exact ⟨hstT, qp_eq_to_R hRmR (by framecalc using hC :
      (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))⟩
  obtain ⟨cs0, den0, cR0, lcNumH, lcDenH, _, _, _, _, _, hlcDen, hdd0, hinvEq, hmonic,
    hldC, hldL, hldLc, hldD, hstD, hraw0⟩ := ca_xgcd_set_den_to_lc hR0ne
    (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆ _) ml)
  obtain ⟨hxgcdSpec, hGlenLe⟩ := qPolyXgcd_finish hA hB hAne hBne hR0 hR0ne hbez hcd
  let G := qPolyMakeMonic R0; let S := qPolyScale ((1 : Rat) / qPolyLead R0) S0
  let T := qPolyScale ((1 : Rat) / qPolyLead R0) T0
  have hSlen : S.length ≤ B.length + 1 := by
    have hinvNz : (1 : Rat) / qPolyLead R0 ≠ 0 := by have := qPolyLead_ne_zero hR0 hR0ne; grind
    rw [show S.length = S0.length from qp_xgcd_scale_len hS0 hinvNz]; exact hS0le
  dsimp only [caXgcdPostExpr, caOp2, caCmp, caOff, caIdx, caAbort, caLdOff, caStOff, caLdIdx,
    caCallZ]
  wp_unfold
  refine ⟨cR0, hldC, BitVec.ofNat 64 cs0.length, hldL, lcNumH, hldLc, lcDenH, hldD, hstD, ?_⟩
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       FlintArenaAt arena arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆
       WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
                WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ Eq mR) mf)
    (fun _ _ mf ⟨stF, hwfF, hExtF, hmf⟩ => by
      obtain ⟨hstT, hmC⟩ := hRel hmf
      wp_unfold; exact ⟨hstT, (hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl hmC⟩)
    (fun Jf hJf => ?_)
  have hrawU := qp_ctxPtrs_unpack (by framecalc using hraw0 :
    (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ _) (storeMem ml i64 (r0 + 8#64) lcNumH))
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, cs0, cs0.getD (cs0.length - 1) 0, cap, dR0, _, hwfL, by framecalc using hrawU, ?_⟩
  dsimp only; intro _ st1 m1 _ hwf1 hExtL1
  have hExt01 := PoolState.Extends.trans hExt0L hExtL1
  constructor
  · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hmonic] at hm1
    have hm1S := qp_xgcd_atCap_mono hExtL1
      (by framecalc using hm1 : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) m1)
    refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, S0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dS0, _, hwf1,
      BigInt.Denotes.mono hExtL1 hdd0, BigInt.Denotes.mono hExtL1 hlcDen,
      by framecalc using hm1S, ?_⟩
    dsimp only; intro _ st2 m2 _ hwf2 hExt12
    have hExt02 := PoolState.Extends.trans hExt01 hExt12
    have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
    constructor
    · intro _ _ hm2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [hinvEq] at hm2
      have hm2T := qp_xgcd_atCap_mono hExtL2
        (by framecalc using hm2 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m2)
      refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, T0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dT0, _, hwf2,
        BigInt.Denotes.mono hExtL2 hdd0, BigInt.Denotes.mono hExtL2 hlcDen,
        by framecalc using hm2T, ?_⟩
      dsimp only; intro _ st3 m3 _ hwf3 hExt23
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      constructor
      · intro _ _ hm3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [hinvEq] at hm3
        have hm3R0 := qp_xgcd_atCap_mono (PoolState.Extends.trans hExt12 hExt23)
          (by framecalc using hm3 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m3)
        have hm3S0 := qp_xgcd_atCap_mono hExt23
          (by framecalc using hm3R0 : (WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆ _) m3)
        let Pgs (ok : BitVec 64) (Ps : Mem 64 → Prop) : Mem 64 → Prop :=
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
          FlintArenaAt arena arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆
          (if ok = 1#64 then WithDom (FmpqPolyAtCap st3 g G allocG) dG
            else WithDom (FmpqPolySlotCap g allocG) dG) ⋆ Ps ⋆
          WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
                   WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆ Eq mR
        refine wp_join_state1 (α := BitVec 64) (fun x => x)
          (fun ok1 mG =>
            (ok1 = 0#64 ∨ ok1 = 1#64) ∧ Pgs ok1 (WithDom (FmpqPolySlotCap s allocS) dS) mG)
          (fun _ ok1 mG ⟨hok1, hmG⟩ => ?_) (fun J1 hJ1 => ?_)
        · wp_unfold
          refine wp_join_state1 (α := BitVec 64) (fun x => x)
            (fun ok2 mS => (ok2 = 0#64 ∨ ok2 = 1#64) ∧
              Pgs ok2 (if ok2 = 1#64 then WithDom (FmpqPolyAtCap st3 s S allocS) dS
                else WithDom (FmpqPolySlotCap s allocS) dS) mS)
            (fun _ ok2 mS ⟨hok2, hmS⟩ => ?_) (fun J2 hJ2 => ?_)
          · wp_unfold
            refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun ok3 mT => ok3 = ok2 ∧ mT = mS)
              (fun _ ok3 mT ⟨hok3Eq, hmTEq⟩ => ?_) (fun J3 hJ3 => ?_)
            · subst hok3Eq; subst hmTEq
              have h2 := ca_at3_slot (by dsimp only [Pgs] at hmS; framecalc using hmS :
                (WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆
                 WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
                          WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆ _) mT)
              obtain ⟨hstT, hmC⟩ := hRel
                (Pg := if ok3 = 1#64 then WithDom (FmpqPolyAtCap st3 g G allocG) dG
                  else WithDom (FmpqPolySlotCap g allocG) dG)
                (Ps := if ok3 = 1#64 then WithDom (FmpqPolyAtCap st3 s S allocS) dS
                  else WithDom (FmpqPolySlotCap s allocS) dS)
                (mF := mT) (by framecalc using h2)
              wp_unfold; refine ⟨hstT, ?_⟩
              rcases hok2 with rfl | rfl
              · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmC
                exact (hDone 0#64 st3 _ (Or.inl rfl) hwf3 hExt03).2 rfl hmC
              · simp only [↓reduceIte] at hmC
                exact (hDone 1#64 st3 _ (Or.inr rfl) hwf3 hExt03).1 rfl G S T hxgcdSpec hmC
            · fbranch _hok2Nz _hok2Z
              · fbranch htNz _ht0; · exact absurd htNz (by decide)
                exact hJ3 ok2 mS ⟨rfl, rfl⟩
              · exact hJ3 ok2 mS ⟨rfl, rfl⟩
          · fbranch hok1Nz hok1Z
            · have h1eq : ok1 = 1#64 := hok1.resolve_left hok1Nz
              subst h1eq; dsimp only [Pgs] at hmG; simp only [↓reduceIte] at hmG
              fbranch _hsNz hs0
              · refine ca_xgcd_set_step hSet (P := S) (alD := allocS) (alS := cap)
                  hwf3 harT (by omega) (by framecalc using hmG)
                  (fun mSs hmSs => hJ2 1#64 mSs ⟨Or.inr rfl, by
                    dsimp only [Pgs]; simp only [↓reduceIte]; framecalc using hmSs⟩)
                  (fun mSs hmSs => by
                    have hgs := qp_xgcd_atCap_to_slot
                      (by framecalc using hmSs : (WithDom (FmpqPolyAtCap st3 g G allocG) dG ⋆
                        _) mSs)
                    exact hJ2 0#64 mSs ⟨Or.inl rfl, by
                      dsimp only [Pgs]
                      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                      framecalc using hgs⟩)
              · exact absurd hs0 hsNe
            · subst hok1Z; exact hJ2 0#64 mG ⟨Or.inl rfl, by
                dsimp only [Pgs] at hmG ⊢
                simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmG ⊢
                exact hmG⟩
        · fbranch _hgNz hg0
          · refine ca_xgcd_set_step hSet (P := G) (alD := allocG) (alS := cap)
              hwf3 harT (by dsimp only [G]; omega) (by framecalc using hm3S0)
              (fun mSg hmSg => hJ1 1#64 mSg ⟨Or.inr rfl, by
                dsimp only [Pgs]; simp only [↓reduceIte]; framecalc using hmSg⟩)
              (fun mSg hmSg => hJ1 0#64 mSg ⟨Or.inl rfl, by
                dsimp only [Pgs]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                framecalc using hmSg⟩)
          · exact absurd hg0 hgNe
      · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have h1 := ca_at2_slot (by framecalc using hm3 :
          (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆
                    _) m3)
        exact hJf () m3 ⟨st3, hwf3, hExt03, by framecalc using h1⟩
    · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have h1 := ca_at2_slot (by framecalc using hm2 :
        (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
                  _) m2)
      exact hJf () m2 ⟨st2, hwf2, hExt02, by framecalc using h1⟩
  · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have h1 := ca_at2_slot (by framecalc using hm1 :
      (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
                _) m1)
    exact hJf () m1 ⟨st1, hwf1, hExt01, by framecalc using h1⟩

private noncomputable abbrev caXgcdShiftExpr
    (arena savedTop loopTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64) (Jnext : Cont []) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop) Blocks.nil)
    fun Jf2 =>
  let cp (dst src : Val i64) k :=
    caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var dst, Arg.var src, ())
      (Expr.jump Jf2.fst ()) k
  cp r0 r1 (cp r1 r2 (cp s0 s1 (cp s1 s2 (cp t0 t1 (cp t1 t2
    (caStOff loopTop arena 8 (Expr.jump Jnext ())))))))

private theorem ca_xgcd_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena savedTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64} {Jnext : Cont []}
    {st4 : PoolState} {arT : ArenaState} {R1 R2 S1 S2 T1 T2 : FmpqPoly} {cap : Nat}
    {dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 : BitVec 64 → Prop} {Rbg : Mem 64 → Prop} {m4 : Mem 64}
    (hwf4 : st4.Wf) (harT : arT.Wf)
    (hR1le : R1.length ≤ cap) (hR2le : R2.length ≤ cap) (hS1le : S1.length ≤ cap)
    (hS2le : S2.length ≤ cap) (hT1le : T1.length ≤ cap) (hT2le : T2.length ≤ cap)
    (hm4 : (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
            WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆
      WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆
      WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
               WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
      WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg) m4)
    (hNext : ∀ m11, (FlintArenaAt arena arT ⋆ WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆
                     WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T2 cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) m11 →
      Jnext () m11)
    (hFail : ∀ mf, (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
                    WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
               WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) mf →
      storeOk mf i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mf i64 (arena + 8#64) savedTop)) :
    wp Γ Q X (caXgcdShiftExpr arena savedTop (BitVec.ofNat 64 arT.top)
      r0 r1 r2 s0 s1 s2 t0 t1 t2 Jnext) m4 := by
  dsimp only [caXgcdShiftExpr, caOp2, caCmp, caOff, caAbort, caStOff, caCallZ]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
     WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
     WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
              WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
     WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
              WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) mf)
    (fun _ _ mf hmf => by obtain ⟨hstT, hret⟩ := hFail mf hmf; wp_unfold; exact ⟨hstT, hret⟩)
    (fun Jf2 hJf2 => ?_)
  refine ca_xgcd_set_step hSet (P := R1) (alD := cap) (alS := cap) hwf4 harT hR1le
    (by framecalc using hm4) (fun m5 hm5 => ?_) (fun m5 hm5 => by
      have h1 := ca_at3_slot (by framecalc using hm5 :
        (WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆ WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆
                  WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m5)
      have h2 := ca_at3_slot (by framecalc using h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m5)
      exact hJf2 () m5 (by framecalc using h2))
  have hm5' := qp_xgcd_atCap_to_slot
    (by framecalc using hm5 : (WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆ _) m5)
  refine ca_xgcd_set_step hSet (P := R2) (alD := cap) (alS := cap) hwf4 harT hR2le
    (by framecalc using hm5') (fun m6 hm6 => ?_) (fun m6 hm6 => by
      have h1 := ca_at3_slot (by framecalc using hm6 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆
                  WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m6)
      have h2 := ca_at3_slot (by framecalc using h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m6)
      exact hJf2 () m6 (by framecalc using h2))
  have hm6' := qp_xgcd_atCap_to_slot
    (by framecalc using hm6 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m6)
  refine ca_xgcd_set_step hSet (P := S1) (alD := cap) (alS := cap) hwf4 harT hS1le
    (by framecalc using hm6') (fun m7 hm7 => ?_) (fun m7 hm7 => by
      have h1 := ca_at3_slot (by framecalc using hm7 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m7)
      have h2 := ca_at3_slot (by framecalc using h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m7)
      exact hJf2 () m7 (by framecalc using h2))
  have hm7' := qp_xgcd_atCap_to_slot
    (by framecalc using hm7 : (WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m7)
  refine ca_xgcd_set_step hSet (P := S2) (alD := cap) (alS := cap) hwf4 harT hS2le
    (by framecalc using hm7') (fun m8 hm8 => ?_) (fun m8 hm8 => by
      have h1 := ca_at3_slot (by framecalc using hm8 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m8)
      have h2 := ca_at3_slot (by framecalc using h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m8)
      exact hJf2 () m8 (by framecalc using h2))
  have hm8' := qp_xgcd_atCap_to_slot
    (by framecalc using hm8 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m8)
  refine ca_xgcd_set_step hSet (P := T1) (alD := cap) (alS := cap) hwf4 harT hT1le
    (by framecalc using hm8') (fun m9 hm9 => ?_) (fun m9 hm9 => by
      have h1 := ca_at3_slot (by framecalc using hm9 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m9)
      have h2 := ca_at3_slot (by framecalc using h1 :
        (WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m9)
      exact hJf2 () m9 (by framecalc using h2))
  have hm9' := qp_xgcd_atCap_to_slot
    (by framecalc using hm9 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m9)
  refine ca_xgcd_set_step hSet (P := T2) (alD := cap) (alS := cap) hwf4 harT hT2le
    (by framecalc using hm9') (fun m10 hm10 => ?_) (fun m10 hm10 => by
      have h1 := ca_at3_slot (by framecalc using hm10 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m10)
      have h2 := ca_at3_slot (by framecalc using h1 :
        (WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m10)
      exact hJf2 () m10 (by framecalc using h2))
  have hm10' := qp_xgcd_atCap_to_slot
    (by framecalc using hm10 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m10)
  obtain ⟨hstL, hm11⟩ := store_cell64 (BitVec.ofNat 64 arT.top)
    (by unfold FlintArenaAt at hm10'; framecalc using hm10' :
      (cell64 (arena + 8#64) (BitVec.ofNat 64 arT.top) ⋆ _) m10)
  have hm11' : (FlintArenaAt arena arT ⋆ WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆
                WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T2 cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg)
      (storeMem m10 i64 (arena + 8#64) (BitVec.ofNat 64 arT.top)) := by
    unfold FlintArenaAt; framecalc using hm11
  wp_unfold; exact ⟨hstL, hNext _ hm11'⟩

private noncomputable abbrev caXgcdLoopExpr (ctx pool arena savedTop loopTop g s
    r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun Js => Blocks.cons (fun _ =>
    caLdOff r1 16 fun len1 =>
    caCmp CmpOp.ugt (Arg.var len1) (Arg.imm 0) fun pg =>
    Expr.jnz (Arg.var pg)
      (caCallZ [i64, i64, i64, i64, i64] "fmpq_poly_divrem"
        (Arg.var ctx, Arg.var q, Arg.var r2, Arg.var r0, Arg.var r1, ())
        (caAbort arena savedTop)
        (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop)
          Blocks.nil) fun Jf1 =>
         let jf := Expr.jump Jf1.fst ()
         caCallZ [i64, i64, i64, i64] "fmpq_poly_mul"
           (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var s1, ()) jf
           (caCallZ [i64, i64, i64, i64] "fmpq_poly_sub"
             (Arg.var ctx, Arg.var s2, Arg.var s0, Arg.var tmp, ()) jf
             (caCallZ [i64, i64, i64, i64] "fmpq_poly_mul"
               (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var t1, ()) jf
               (caCallZ [i64, i64, i64, i64] "fmpq_poly_sub"
                 (Arg.var ctx, Arg.var t2, Arg.var t0, Arg.var tmp, ()) jf
                 (caXgcdShiftExpr arena savedTop loopTop r0 r1 r2 s0 s1 s2 t0 t1 t2 Js.fst))))))
      (caXgcdPostExpr pool arena savedTop g s r0 s0 t0)) Blocks.nil)
    fun Js => Expr.jump Js.fst ()

private theorem ca_xgcd_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64}
    {st : PoolState} {ar arT : ArenaState} {A B : FmpqPoly} {allocG allocS cap : Nat}
    {dG dS dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mR m0 : Mem 64}
    (hgNe : g ≠ 0#64) (hsNe : s ≠ 0#64) (hqNe : q ≠ 0#64) (hr2Ne : r2 ≠ 0#64)
    (hRmR : R mR) (hwf : st.Wf) (harT : arT.Wf) (hExtFT : ar.clearRetired.Extends arT)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcap : cap = A.length + B.length + 2)
    (hFitG : min A.length B.length ≤ allocG) (hFitS : B.length + 1 ≤ allocS)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
        (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ arT.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arT.top - ar.top) k)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st arT ⋆ MemDom ar.retired ⋆
      WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
               WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st s0 qPolyOne cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st s1 [] cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolyAtCap st t0 [] cap) dT0 ⋆ WithDom (FmpqPolyAtCap st t1 qPolyOne cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
      WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ Eq mR) m0)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
         WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (caXgcdLoopExpr ctx pool arena (BitVec.ofNat 64 ar.top) (BitVec.ofNat 64 arT.top)
      g s r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp) m0 := by
  let dRest : BitVec 64 → Prop := fun k =>
    dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k
  have hPackRest : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
                WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
                WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
                R') m' →
      (MemDom dRest ⋆ R') m' := by
    intro R' m' hm'
    have h1 := ca_slots4_memDom (by framecalc using hm' :
      (WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
                WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆ _) m')
    have h2 := ca_slots4_memDom (by framecalc using h1 :
      (WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
                WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ _) m')
    have hm1 := memDom_merge (by framecalc using h2 :
      (MemDom (fun k => dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k) ⋆
       MemDom (fun k => dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) ⋆ _) m')
    have hEq : (fun k => (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k) ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) = dRest :=
      funext fun _ => propext (by dsimp only [dRest]; grind)
    rw [hEq] at hm1; framecalc using hm1
  let AllSlot (stF : PoolState) : Mem 64 → Prop :=
    FlintPolyCtxPtrs ctx pool arena stF arT ⋆ MemDom ar.retired ⋆
      WithDom (FmpqPolySlotCap g allocG) dG ⋆
    WithDom (FmpqPolySlotCap s allocS) dS ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
             WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
    WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
             WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆ WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
    WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
             WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ Eq mR
  have hFail11 : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF → AllSlot stF mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
    intro stF mF hwfF hExtF hmF
    dsimp only [AllSlot] at hmF
    have hR := hPackRest (m' := mF) (by framecalc using hmF)
    have hU := qp_ctxPtrs_unpack (by framecalc using hR : (FlintPolyCtxPtrs ctx pool arena stF arT ⋆
      _) mF)
    have h0 := ca_slots2_memDom (by framecalc using hU : (WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
      WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ _) mF)
    have h1 := withDom_toMemDom (by framecalc using h0 : (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
      _) mF)
    have m1 := memDom_merge
      (by framecalc using h1 : (MemDom (fun k => dS0 k ∨ dT0 k) ⋆ MemDom dRest ⋆ _) mF)
    have m2 := memDom_merge (by framecalc using m1 : (MemDom dR0 ⋆ MemDom _ ⋆ _) mF)
    have hEq : (fun k => dR0 k ∨ (dS0 k ∨ dT0 k) ∨ dRest k) =
        (fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) := funext fun _ => propext (by grind)
    rw [hEq] at m2
    obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := arT)
      (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mF) harT
      hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (by framecalc using m2)
    have hC : (CaPolyCtxPtrs ctx pool arena stF ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
        WithDom (FmpqPolySlotCap s allocS) dS ⋆
                 Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      unfold CaPolyCtxPtrs; framecalc using hmRel
    exact ⟨hstT, (hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl
      (qp_eq_to_R hRmR (by framecalc using hC :
        (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))))⟩
  dsimp only [caXgcdLoopExpr, caOp2, caCmp, caOff, caAbort, caLdOff, caCallZ]
  refine wp_loop_group (ts := []) (Inv := fun mu _ ml =>
    ∃ (stL : PoolState) (R0 R1 S0 S1 T0 T1 : FmpqPoly),
      stL.Wf ∧ st.Extends stL ∧ R1.length = mu ∧ qPolyIsNormal R0 ∧ qPolyIsNormal R1 ∧ R0 ≠ [] ∧
      qPolyIsNormal S0 ∧ qPolyIsNormal S1 ∧ qPolyIsNormal T0 ∧ qPolyIsNormal T1 ∧
      R0.length ≤ cap ∧ R1.length ≤ cap ∧
      (S0 = [] ∨ S0.length + R1.length ≤ B.length + 1) ∧
      (S1 = [] ∨ S1.length + R0.length ≤ B.length + 1) ∧
      (T0 = [] ∨ T0.length + R1.length ≤ A.length + 1) ∧
      (T1 = [] ∨ T1.length + R0.length ≤ A.length + 1) ∧
      qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0 ∧
      qPolyAdd (qPolyMul S1 A) (qPolyMul T1 B) = R1 ∧
      (∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ (qPolyDivides d R0 ∧ qPolyDivides d R1)) ∧
      (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ MemDom ar.retired ⋆
       WithDom (FmpqPolySlotCap g allocG) dG ⋆
       WithDom (FmpqPolySlotCap s allocS) dS ⋆ WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆
                WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
       WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆
                WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆
                WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
       WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
                Eq mR) ml) ?_ ?_
  · intro _J mu _ ml ih ⟨stL, R0, R1, S0, S1, T0, T1, hwfL, hExt0L, hmu, hR0n, hR1n, hR0ne,
      hS0n, hS1n, hT0n, hT1n, hR0le, hR1le, hS0d, hS1d, hT0d, hT1d, hbez0, hbez1, hcdL, hml⟩
    obtain ⟨cs1, _, _, _, _, _, _, _, _, _, _, hPl1, _, _, hlt1, _, _, _, hflat1⟩ :=
      fmpqPolyAtCap_withDom_unpack
        (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ _) ml)
    have hl1Nat : (BitVec.ofNat 64 cs1.length).toNat = R1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hPl1]
    wp_unfold; refine ⟨BitVec.ofNat 64 cs1.length, loadVal_cell64 (by framecalc using hflat1), ?_⟩
    fbranch hr1Pos hr1Zero
    · have hR1pos : 0 < R1.length := by rw [← hl1Nat]; exact hr1Pos
      have hR1ne : R1 ≠ [] := fun h => by rw [h] at hR1pos; simp at hR1pos
      refine wp_call_spec hDivrem ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stL, arT, R0, R1, cap, cap, cap, cap, dQ, dR2, dR0, dR1, _, hwfL, harT,
        by rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne]; framecalc using hml, ?_⟩
      dsimp only; intro _ stD arD alQ alR2 dQ' dR2' mD _ hwfD hExtLD _ _ _ hNoRD
      have hExt0D := PoolState.Extends.trans hExt0L hExtLD
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        hNoRD (Or.inr (by split <;> omega)) (Or.inr (by split <;> omega))
      rw [h1, h2, h3, h4, h5]
      constructor
      · intro _ Qp R2 hdiv hmD; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [qp_xgcd_optAt_some hqNe, qp_xgcd_optAt_some hr2Ne] at hmD
        obtain ⟨hbez2, hcd2, hS1N, hS2N, hT1N, hT2N, hqs1Le, hqt1Le⟩ :=
          qPolyXgcd_step hA hB hAne hBne hR0n hR1n hR1ne hS0n hS1n hT0n hT1n
            hdiv hbez0 hbez1 hcdL hS0d hS1d hT0d hT1d
        have hR2lt : R2.length < R1.length := by
          rcases hdiv.2.2.2.1 with rfl | h; simp; omega; rw [← hR1n] at h; exact h
        have hS0le : S0.length ≤ B.length + 1 := by rcases hS0d with h | h; rw [h]; simp; omega
        have hS1le : S1.length ≤ B.length + 1 := by rcases hS1d with h | h; rw [h]; simp; omega
        have hT0le : T0.length ≤ A.length + 1 := by rcases hT0d with h | h; rw [h]; simp; omega
        have hT1le : T1.length ≤ A.length + 1 := by rcases hT1d with h | h; rw [h]; simp; omega
        have hS2le : (qPolySub S0 (qPolyMul Qp S1)).length ≤ B.length + 1 := by
          rcases hS2N with h | h; rw [h]; simp; omega
        have hT2le : (qPolySub T0 (qPolyMul Qp T1)).length ≤ A.length + 1 := by
          rcases hT2N with h | h; rw [h]; simp; omega
        have hqLenLe : Qp.length ≤ R0.length := by
          have ⟨_, hqc⟩ := qPolyDivrem_q_length hR0n hR1n hdiv
          rcases hqc with rfl | ⟨_, hql⟩; simp; omega
        refine wp_join_state0 (α := Unit)
          (fun _ mf => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧ AllSlot stF mf)
          (fun _ _ mf ⟨stF, hwfF, hExtF, hmf⟩ => by
            obtain ⟨hstT, hret⟩ := hFail11 hwfF hExtF hmf; wp_unfold; exact ⟨hstT, hret⟩)
          (fun Jf1 hJf1 => ?_)
        have hmD1 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmD : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) mD)
        have hmD2 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmD1 : (WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ _) mD)
        have hmD3 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmD2 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) mD)
        have hmD4 := qp_xgcd_atCap_mono hExtLD
          (by framecalc using hmD3 : (WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) mD)
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, stD, arT, Qp, S1, cap, cap, cap, dTmp, dQ, dS1, _, hwfD, harT,
          by framecalc using hmD4, ?_⟩
        dsimp only; intro _ st1 ar1 al1 dTmp' m1 _ hwf1 hExtD1 _ _ _ hNoR1
        have hExt01 := PoolState.Extends.trans hExt0D hExtD1
        obtain ⟨h1, h2, h3⟩ := hNoR1 (by
          by_cases h0 : Qp = [] ∨ S1 = []
          · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
          · simp only [h0, ↓reduceIte]
            have := qPolyMul_length_eq hdiv.2.1 hS1n
              (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h))
            omega)
        rw [h1, h2, h3]
        constructor
        · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hm1S0 := qp_xgcd_atCap_mono hExtD1
            (by framecalc using hm1 : (WithDom (FmpqPolyAtCap stD s0 S0 cap) dS0 ⋆ _) m1)
          refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st1, arT, S0, qPolyMul Qp S1, cap, cap, cap, dS2, dS0, dTmp, _,
            hwf1, harT, by framecalc using hm1S0, ?_⟩
          dsimp only; intro _ st2 ar2 al2 dS2' m2 _ hwf2 hExt12 _ _ _ hNoR2
          have hExt02 := PoolState.Extends.trans hExt01 hExt12
          obtain ⟨h1, h2, h3⟩ := hNoR2 (by omega); rw [h1, h2, h3]
          constructor
          · intro _ hm2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hExtD2 := PoolState.Extends.trans hExtD1 hExt12
            have hm2Q := qp_xgcd_atCap_mono hExt12
              (by framecalc using hm2 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m2)
            have hm2T1 := qp_xgcd_atCap_mono hExtD2
              (by framecalc using hm2Q : (WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ _) m2)
            have hm2Tmp := qp_xgcd_atCap_to_slot (by framecalc using hm2T1 :
              (WithDom (FmpqPolyAtCap st2 tmp (qPolyMul Qp S1) cap) dTmp ⋆ _) m2)
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st2, arT, Qp, T1, cap, cap, cap, dTmp, dQ, dT1, _, hwf2, harT,
              by framecalc using hm2Tmp, ?_⟩
            dsimp only; intro _ st3 ar3 al3 dTmp3 m3 _ hwf3 hExt23 _ _ _ hNoR3
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            obtain ⟨h1, h2, h3⟩ := hNoR3 (by
              by_cases h0 : Qp = [] ∨ T1 = []
              · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
              · simp only [h0, ↓reduceIte]
                have := qPolyMul_length_eq hdiv.2.1 hT1n
                  (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h)); omega)
            rw [h1, h2, h3]
            constructor
            · intro _ hm3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hm3T0 := qp_xgcd_atCap_mono (PoolState.Extends.trans hExtD2 hExt23)
                (by framecalc using hm3 : (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m3)
              refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, st3, arT, T0, qPolyMul Qp T1, cap, cap, cap, dT2, dT0, dTmp, _,
                hwf3, harT, by framecalc using hm3T0, ?_⟩
              dsimp only; intro _ st4 ar4 al4 dT2' m4 _ hwf4 hExt34 _ _ _ hNoR4
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              have hExtD4 := PoolState.Extends.trans (PoolState.Extends.trans hExtD2 hExt23) hExt34
              obtain ⟨h1, h2, h3⟩ := hNoR4 (by omega); rw [h1, h2, h3]
              constructor
              · intro _ hm4; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                have hm4a := qp_xgcd_atCap_mono hExtD4
                  (by framecalc using hm4 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) m4)
                have hm4b := qp_xgcd_atCap_mono hExtD4
                  (by framecalc using hm4a : (WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m4)
                have hm4c := qp_xgcd_atCap_mono
                  (PoolState.Extends.trans hExt12 (PoolState.Extends.trans hExt23 hExt34))
                  (by framecalc using hm4b : (WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆ _) m4)
                have hm4d := qp_xgcd_atCap_mono (PoolState.Extends.trans hExt23 hExt34)
                  (by framecalc using hm4c :
                    (WithDom (FmpqPolyAtCap st2 s2 (qPolySub S0 (qPolyMul Qp S1)) cap) dS2 ⋆ _) m4)
                have hm4e := qp_xgcd_atCap_mono hExt34
                  (by framecalc using hm4d : (WithDom (FmpqPolyAtCap st3 t1 T1 cap) dT1 ⋆ _) m4)
                have hm4s1 := ca_at3_slot (by framecalc using hm4e :
                  (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆
                            WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆
                            WithDom (FmpqPolyAtCap st4 t0 T0 cap) dT0 ⋆ _) m4)
                have hm4s2 := ca_at2_slot (by framecalc using hm4s1 :
                  (WithDom (FmpqPolyAtCap st3 q Qp cap) dQ ⋆
                            WithDom (FmpqPolyAtCap st4 tmp (qPolyMul Qp T1) cap) dTmp ⋆ _) m4)
                have hm4U := qp_ctxPtrs_unpack
                  (by framecalc using hm4s2 : (FlintPolyCtxPtrs ctx pool arena st4 arT ⋆ _) m4)
                exact ca_xgcd_shift_wp hSet
                  (R1 := R1) (R2 := R2) (S1 := S1) (S2 := qPolySub S0 (qPolyMul Qp S1))
                  (T1 := T1) (T2 := qPolySub T0 (qPolyMul Qp T1))
                  (dR0 := dR0) (dR1 := dR1) (dR2 := dR2) (dS0 := dS0) (dS1 := dS1) (dS2 := dS2)
                  (dT0 := dT0) (dT1 := dT1) (dT2 := dT2) (m4 := m4)
                  hwf4 harT hR1le (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by framecalc using hm4U)
                  (fun m11 hm11 => by
                    have hC := qp_ctxPtrs_pack (by framecalc using hm11 :
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                       FlintArenaAt arena arT ⋆ _) m11)
                    exact ih R2.length () m11 (by omega)
                      ⟨st4, R1, R2, S1, qPolySub S0 (qPolyMul Qp S1), T1,
                       qPolySub T0 (qPolyMul Qp T1), hwf4, hExt04, rfl, hR1n, hdiv.2.2.1,
                       hR1ne, hS1n, qPolyIsNormal_sub _ _, hT1n, qPolyIsNormal_sub _ _,
                       hR1le, by omega, hS1N, hS2N, hT1N, hT2N, hbez1, hbez2, hcd2,
                       by framecalc using hC⟩)
                  (fun mf hmf => by
                    have hC := qp_ctxPtrs_pack (by framecalc using hmf :
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                       FlintArenaAt arena arT ⋆ _) mf)
                    exact hFail11 hwf4 hExt04 (by dsimp only [AllSlot]; framecalc using hC))
              · intro _ hm4; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have h1 := ca_at3_slot (by framecalc using hm4 :
                  (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆
                            WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
                            WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m4)
                have h2 := ca_at3_slot (by framecalc using h1 :
                  (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆
                            WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆
                            WithDom (FmpqPolyAtCap st2 s2 _ cap) dS2 ⋆ _) m4)
                have h3 := ca_at3_slot (by framecalc using h2 :
                  (WithDom (FmpqPolyAtCap st4 t0 T0 cap) dT0 ⋆
                            WithDom (FmpqPolyAtCap st3 t1 T1 cap) dT1 ⋆
                            WithDom (FmpqPolyAtCap st3 q Qp cap) dQ ⋆ _) m4)
                have h4 := qp_xgcd_atCap_to_slot (by framecalc using h3 :
                  (WithDom (FmpqPolyAtCap st4 tmp _ cap) dTmp ⋆ _) m4)
                exact hJf1 () m4 ⟨st4, hwf4, hExt04, by dsimp only [AllSlot]; framecalc using h4⟩
            · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have h1 := ca_at3_slot (by framecalc using hm3 :
                (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆
                          WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
                          WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m3)
              have h2 := ca_at3_slot (by framecalc using h1 :
                (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆
                          WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆
                          WithDom (FmpqPolyAtCap st2 s2 _ cap) dS2 ⋆ _) m3)
              have h3 := ca_at3_slot (by framecalc using h2 :
                (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆
                          WithDom (FmpqPolyAtCap st3 t1 T1 cap) dT1 ⋆
                          WithDom (FmpqPolyAtCap st3 q Qp cap) dQ ⋆ _) m3)
              exact hJf1 () m3 ⟨st3, hwf3, hExt03, by dsimp only [AllSlot]; framecalc using h3⟩
          · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have h1 := ca_at3_slot (by framecalc using hm2 :
              (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆
               WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
                        WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m2)
            have h2 := ca_at3_slot (by framecalc using h1 :
              (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆
                        WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m2)
            have h3 := ca_at3_slot (by framecalc using h2 :
              (WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆
                        WithDom (FmpqPolyAtCap st2 tmp _ cap) dTmp ⋆ _) m2)
            exact hJf1 () m2 ⟨st2, hwf2, hExt02, by dsimp only [AllSlot]; framecalc using h3⟩
        · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have h1 := ca_at3_slot (by framecalc using hm1 :
            (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
                      WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m1)
          have h2 := ca_at3_slot (by framecalc using h1 :
            (WithDom (FmpqPolyAtCap stD s0 S0 cap) dS0 ⋆ WithDom (FmpqPolyAtCap st1 s1 S1 cap) dS1 ⋆
                      WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m1)
          have h3 := ca_at2_slot (by framecalc using h2 :
            (WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆
                      _) m1)
          exact hJf1 () m1 ⟨st1, hwf1, hExt01, by dsimp only [AllSlot]; framecalc using h3⟩
      · intro _ hmD; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne] at hmD
        have h1 := ca_at3_slot (by framecalc using hmD :
          (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
                    WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) mD)
        have h2 := ca_at3_slot (by framecalc using h1 :
          (WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
                    WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) mD)
        exact hFail11 (mF := mD) hwfD hExt0D (by dsimp only [AllSlot]; framecalc using h2)
    · have hR10 : R1 = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hl1Nat]; exact Nat.le_zero.mp hr1Zero)
      have h3 := ca_at3_slot (by framecalc using hml :
        (WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆
                  WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) ml)
      have hR := hPackRest (m' := ml) (by framecalc using h3)
      have hS0le : S0.length ≤ B.length + 1 := by rcases hS0d with h | h; rw [h]; simp; omega
      exact ca_xgcd_post_wp hCan hScale hSet hgNe hsNe hRmR hwfL hExt0L harT hExtFT hcov
        hA hB hAne hBne hR0n hR0ne hS0n hbez0
        (fun d => (hcdL d).trans
          (by rw [hR10]; exact ⟨fun h => h.1, fun h => ⟨h, qPolyDivides_zero d⟩⟩))
        hS0le hFitG hFitS (by framecalc using hR) hDone
  · intro Jw hJw; wp_unfold
    refine hJw B.length () m0 ⟨st, A, B, qPolyOne, [], [], qPolyOne, hwf, PoolState.Extends.refl st,
      rfl, hA, hB, hAne, qPolyIsNormal_one, qPolyIsNormal_nil, qPolyIsNormal_nil, qPolyIsNormal_one,
      by omega, by omega, Or.inr (by change 1 + B.length ≤ B.length + 1; omega), Or.inl rfl,
      Or.inl rfl, Or.inr (by change 1 + A.length ≤ A.length + 1; omega), ?_, ?_, fun _ => Iff.rfl,
      hm0⟩
    · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hA; intro z
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_one,
        evalQPolyComplex_nil]; simp only [cAdd_eq, cMul_eq]; grind
    · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hB; intro z
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_one,
        evalQPolyComplex_nil]; simp only [cAdd_eq, cMul_eq]; grind

private noncomputable abbrev caXgcdInitLoopExpr (ctx pool arena savedTop g s a b
    r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop) Blocks.nil)
    fun Jif =>
  let jf := Expr.jump Jif.fst ()
  caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var r0, Arg.var a, ()) jf
    (caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var r1, Arg.var b, ()) jf
      (caCallZ [i64, i64] "fmpq_poly_one" (Arg.var arena, Arg.var s0, ()) jf
        (caCallZ [i64, i64] "fmpq_poly_one" (Arg.var arena, Arg.var t1, ()) jf
          (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var s1, ()) fun _ =>
           Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var t0, ()) fun _ =>
           caLdOff arena 8 fun loopTop =>
           caXgcdLoopExpr ctx pool arena savedTop loopTop g s
             r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP))))

private theorem ca_xgcd_init_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hSetCa : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s a b r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64}
    {st : PoolState} {ar a11 : ArenaState} {A B : FmpqPoly} {allocG allocS cap : Nat}
    {dG dS dR0 dR1 dR2 dS0 dS1 dS2t dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mR m11 : Mem 64}
    (hgNe : g ≠ 0#64) (hsNe : s ≠ 0#64) (hqn' : qP ≠ 0#64) (hr2n' : r2 ≠ 0#64)
    (hRmR : R mR) (hrA : FmpqPolyReads st mR a A) (hrB : FmpqPolyReads st mR b B)
    (hwf : st.Wf) (ha11 : a11.Wf) (hE11 : ar.clearRetired.Extends a11)
    (hAnorm : qPolyIsNormal A) (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcap : cap = A.length + B.length + 2)
    (hFitG : min A.length B.length ≤ allocG) (hFitS : B.length + 1 ≤ allocS)
    (hcovAll : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
      (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2t k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (a11.top - ar.top) k)
    (hm11 : (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
              WithDom (FmpqPolySlotCap s allocS) dS ⋆
      WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
               WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
      WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
               WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
      WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap qP cap) dQ ⋆
               WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆ Eq mR) m11)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
         WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m'))
    (hFailInit : ∀ {mf : Mem 64},
      (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
               WithDom (FmpqPolySlotCap s allocS) dS ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
                WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
                WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap qP cap) dQ ⋆
                WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆ Eq mR) mf →
      storeOk mf i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (caXgcdInitLoopExpr ctx pool arena (BitVec.ofNat 64 ar.top) g s a b
      r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP) m11 := by
  dsimp only [caXgcdInitLoopExpr, caOp2, caCmp, caOff, caAbort, caLdOff, caCallZ]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
     BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
       WithDom (FmpqPolySlotCap s allocS) dS ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
     WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
              WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
     WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆ WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
              WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
     WithDom (FmpqPolySlotCap qP cap) dQ ⋆ WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆ Eq mR) mf)
    (fun _ _ mf hmf => by obtain ⟨hstT, hret⟩ := hFailInit hmf; wp_unfold; exact ⟨hstT, hret⟩)
    (fun Jif hJif => ?_)
  have hSetReads : ∀ {dst : Val i64} {P : FmpqPoly} {dD : BitVec 64 → Prop}
      {R' : Mem 64 → Prop} {mx : Mem 64} {src : Val i64},
      FmpqPolyReads st mR src P →
      (FlintArenaAt arena a11 ⋆ WithDom (FmpqPolySlotCap dst cap) dD ⋆ R' ⋆ Eq mR) mx →
      (FlintArenaAt arena a11 ⋆ WithDom (FmpqPolySlotCap dst cap) dD ⋆
        (fun mX => FmpqPolyReads st mX src P ∧ (R' ⋆ Eq mR) mX)) mx := by
    intro dst P dD R' mx src hrP hmx
    have h1 : ((FlintArenaAt arena a11 ⋆ WithDom (FmpqPolySlotCap dst cap) dD) ⋆ (R' ⋆
                Eq mR)) mx := by
      framecalc using hmx
    rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
    rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
    exact sep_iff.mpr ⟨mA, mC.union mR, rfl, hd, hA',
      ⟨FmpqPolyReads.mono_mem memSub_union_right hrP,
       sep_iff.mpr ⟨mC, mR, rfl, hdC, hC, rfl⟩⟩⟩
  refine wp_call_spec hSetCa ?_; dsimp only [vals, Arg.val]
  refine Or.inr ⟨st, a11, A, cap, dR0, _, hwf, ha11, hSetReads hrA (by framecalc using hm11), ?_⟩
  dsimp only; intro _ ar' al' d' mi1 _ _ _ _ hNoR
  obtain ⟨h1, h2, h3⟩ := hNoR (by omega); rw [h1, h2, h3]
  constructor
  · intro _ hmi1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_call_spec hSetCa ?_; dsimp only [vals, Arg.val]
    refine Or.inr ⟨st, a11, B, cap, dR1, _, hwf, ha11, hSetReads hrB (by framecalc using hmi1), ?_⟩
    dsimp only; intro _ ar' al' d' mi2 _ _ _ _ hNoR
    obtain ⟨h1, h2, h3⟩ := hNoR (by omega); rw [h1, h2, h3]
    constructor
    · intro _ hmi2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
      refine ⟨st, a11, cap, dS0, _, hwf, ha11, by framecalc using hmi2, ?_⟩
      dsimp only; intro _ ar' al' d' mi3 _ _ _ _ hNoR
      obtain ⟨h1, h2, h3⟩ := hNoR (by omega); rw [h1, h2, h3]
      constructor
      · intro _ hmi3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
        refine ⟨st, a11, cap, dT1, _, hwf, ha11, by framecalc using hmi3, ?_⟩
        dsimp only; intro _ ar' al' d' mi4 _ _ _ _ hNoR
        obtain ⟨h1, h2, h3⟩ := hNoR (by omega); rw [h1, h2, h3]
        constructor
        · intro _ hmi4; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cap, dS1, _, hwf, by framecalc using hmi4, ?_⟩
          dsimp only; intro mi5 hmi5
          change (WithDom (FmpqPolyAtCap st s1 [] cap) dS1 ⋆ _) mi5 at hmi5
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cap, dT0, _, hwf, by framecalc using hmi5, ?_⟩
          dsimp only; intro mi6 hmi6
          change (WithDom (FmpqPolyAtCap st t0 [] cap) dT0 ⋆ _) mi6 at hmi6
          have hldLtop : loadVal mi6 i64 (arena + 8#64) = some (BitVec.ofNat 64 a11.top) :=
            loadVal_cell64 (by unfold FlintArenaAt at hmi6; framecalc using hmi6)
          wp_unfold; refine ⟨BitVec.ofNat 64 a11.top, hldLtop, ?_⟩
          have hC := qp_ctxPtrs_pack (by framecalc using hmi6 :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena a11 ⋆ _) mi6)
          exact ca_xgcd_loop_wp hDivrem hMul hSub hSet hCan hScale (cap := cap)
            hgNe hsNe hqn' hr2n' hRmR hwf ha11 hE11 hAnorm hBnorm hAne hBne hcap
            hFitG hFitS hcovAll (by framecalc using hC) hQ
        · intro _ hmi4; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have h3 := ca_at3_slot (by framecalc using hmi4 :
            (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆
                      WithDom (FmpqPolyAtCap st s0 qPolyOne cap) dS0 ⋆ _) mi4)
          exact hJif () mi4 (by framecalc using h3)
      · intro _ hmi3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have h2 := ca_at2_slot (by framecalc using hmi3 :
          (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆
                    _) mi3)
        exact hJif () mi3 (by framecalc using h2)
    · intro _ hmi2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have h1 := qp_xgcd_atCap_to_slot
        (by framecalc using hmi2 : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mi2)
      exact hJif () mi2 (by framecalc using h1)
  · intro _ hmi1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    exact hJif () mi1 (by framecalc using hmi1)

public section

/-- `fmpq_poly_xgcd(ctx, g, s, 0, a, b) -> {0, 1}` (`fmpqPolyXgcdInvmodReadsSpec`). -/
theorem fmpq_poly_xgcd_invmod_reads_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hSetCa : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec) :
    ∀ xs m Q X, fmpqPolyXgcdInvmodReadsSpec xs m Q X → Func.wp Γ fmpq_poly_xgcd.body xs m Q X := by
  rintro ⟨ctx, g, s, t, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocG, allocS, dG, dS, R,
     ht0, hgNe, hsNe, hwf, harWf, hAne, hBne, hFitG, hFitS, hm, hQ⟩
  subst ht0
  obtain ⟨mH, mR, hmU, hdHR, hH, hrA, hrB, hRmR⟩ := sep_iff.mp hm
  have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
      WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mH, mR, hmU, hdHR, hH, rfl⟩
  obtain ⟨csA, da, _, _, _, _, _, _, hPA, hPlA, hltA, _, _, _, hldLA, _⟩ := qp_reads_unpack hrA
  obtain ⟨csB, db, _, _, _, _, _, _, hPB, hPlB, hltB, _, _, _, hldLB, _⟩ := qp_reads_unpack hrB
  have hAnorm : qPolyIsNormal A := by rw [hPA]; exact qPolyOfZPoly_isNormal _ _
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlaNe : BitVec.ofNat 64 csA.length ≠ 0#64 := fun h =>
    hAne (List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat h; rw [hlaNat] at this; omega))
  have hlbNe : BitVec.ofNat 64 csB.length ≠ 0#64 := fun h =>
    hBne (List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat h; rw [hlbNat] at this; omega))
  have hctxFlat : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
      WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) m := by
    unfold CaPolyCtxPtrs at hmEq; framecalc using hmEq
  dsimp only [Func.wp, fmpq_poly_xgcd, fmpq_poly_xgcd_body]
  wp_unfold
  refine ⟨arena, loadVal_cell64 (by framecalc using hctxFlat),
    pool, loadVal_cell64 (by framecalc using hctxFlat),
    BitVec.ofNat 64 csA.length, qp_eq_loadVal hldLA (by framecalc using hctxFlat : (_ ⋆ Eq mR) m),
    BitVec.ofNat 64 csB.length, qp_eq_loadVal hldLB (by framecalc using hctxFlat : (_ ⋆
      Eq mR) m), ?_⟩
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m)
    (fun _ _ _ h => h ▸ ?_) (fun J0 hJ0 => ?_)
  · wp_unfold
    fbranch hlb0 _hlbNz; · exact absurd hlb0 hlbNe
    fbranch hla0 _hlaNz; · exact absurd hla0 hlaNe
    obtain ⟨minl, hminDef⟩ : ∃ x : Nat, x = min csA.length csB.length := ⟨_, rfl⟩
    refine wp_join_state1 (α := BitVec 64) (fun x => x)
      (fun minBv m1 => m1 = m ∧ minBv.toNat = minl)
      (fun _ minBv m1 ⟨hm1, hminEq⟩ => ?_) (fun Jmn hJmn => ?_)
    · subst hm1; wp_unfold
      -- fit_length(g, minl): zero realloc since minl ≤ allocG
      refine wp_join_state0 (α := Unit) (fun _ mf1 =>
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf1)
        (fun _ _ mf1 hmf1 => ?_) (fun Jfg hJfg => ?_)
      · wp_unfold
        -- fit_length(s, lb + 1): zero realloc since lb + 1 ≤ allocS
        refine wp_join_state0 (α := Unit) (fun _ mf2 =>
          (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
           WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf2)
          (fun _ _ mf2 hmf2 => ?_) (fun Jfs hJfs => ?_)
        · wp_unfold
          -- fit_length(t=0, la + 1): skipped since t = 0
          refine wp_join_state0 (α := Unit) (fun _ mf3 => mf3 = mf2)
            (fun _ _ _ h => h ▸ ?_) (fun Jft hJft => ?_)
          · -- 11 temp allocations + init + loop
            let cap := csA.length + csB.length + 2
            have hcapNat : (BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length + 2).toNat =
                cap := by
              rw [BitVec.toNat_add, BitVec.toNat_add, hlaNat, hlbNat,
                show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hmf2U := qp_ctxPtrs_unpack
              (by framecalc using hmf2 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) mf2)
            have hldTop : loadVal mf2 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
              loadVal_cell64 (by unfold FlintArenaAt at hmf2U; framecalc using hmf2U)
            wp_unfold; refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
            have hEnter := arena_enter_frame (by framecalc using hmf2U : (FlintArenaAt arena ar ⋆
              _) mf2)
            let Rf : Mem 64 → Prop := MemDom ar.retired ⋆ cell64 ctx pool ⋆
              cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
              WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR
            have hE0 : (FlintArenaAt arena ar.clearRetired ⋆ (emp ⋆ Rf)) mf2 := by
              dsimp only [Rf]; framecalc using hEnter
            have hT0 : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
                (emp ⋆ R') m' → (MemDom (fun _ => False) ⋆
                 R') m' := fun h => by rw [memDom_empty]; exact h
            have hC0 : ∀ k, ((False : Prop) ∨ ar.clearRetired.retired k) ↔
                inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.clearRetired.top - ar.top) k :=
                  fun k => by
              simp [ArenaState.clearRetired, inRange]
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨ar.clearRetired, emp ⋆
              Rf, ArenaState.Wf.clearRetired harWf, by rw [hcapNat]; omega,
              by rw [hcapNat]; omega, hE0, ?_⟩
            dsimp only; intro r0 a1 m1 ha1 he1 hr1
            obtain ⟨dR0, hE1, hC1, hT1, _, hm1⟩ :=
              ca_alloc_temp_chain_step (m := m1) ha1 (ArenaState.Extends.refl _) he1 hC0 hT0 hr1
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a1, _, ha1, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm1, ?_⟩
            dsimp only; intro r1 a2 m2 ha2 he2 hr2
            obtain ⟨dR1, hE2, hC2, hT2, _, hm2⟩ :=
              ca_alloc_temp_chain_step (m := m2) ha2 hE1 he2 hC1 hT1 hr2
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a2, _, ha2, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm2, ?_⟩
            dsimp only; intro r2 a3 m3 ha3 he3 hr3
            obtain ⟨dR2, hE3, hC3, hT3, _, hm3⟩ :=
              ca_alloc_temp_chain_step (m := m3) ha3 hE2 he3 hC2 hT2 hr3
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a3, _, ha3, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm3, ?_⟩
            dsimp only; intro s0 a4 m4 ha4 he4 hr4
            obtain ⟨dS0, hE4, hC4, hT4, _, hm4⟩ :=
              ca_alloc_temp_chain_step (m := m4) ha4 hE3 he4 hC3 hT3 hr4
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a4, _, ha4, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm4, ?_⟩
            dsimp only; intro s1 a5 m5 ha5 he5 hr5
            obtain ⟨dS1, hE5, hC5, hT5, _, hm5⟩ :=
              ca_alloc_temp_chain_step (m := m5) ha5 hE4 he5 hC4 hT4 hr5
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a5, _, ha5, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm5, ?_⟩
            dsimp only; intro s2 a6 m6 ha6 he6 hr6
            obtain ⟨dS2t, hE6, hC6, hT6, _, hm6⟩ :=
              ca_alloc_temp_chain_step (m := m6) ha6 hE5 he6 hC5 hT5 hr6
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a6, _, ha6, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm6, ?_⟩
            dsimp only; intro t0 a7 m7 ha7 he7 hr7
            obtain ⟨dT0, hE7, hC7, hT7, _, hm7⟩ :=
              ca_alloc_temp_chain_step (m := m7) ha7 hE6 he7 hC6 hT6 hr7
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a7, _, ha7, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm7, ?_⟩
            dsimp only; intro t1 a8 m8 ha8 he8 hr8
            obtain ⟨dT1, hE8, hC8, hT8, _, hm8⟩ :=
              ca_alloc_temp_chain_step (m := m8) ha8 hE7 he8 hC7 hT7 hr8
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a8, _, ha8, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm8, ?_⟩
            dsimp only; intro t2 a9 m9 ha9 he9 hr9
            obtain ⟨dT2, hE9, hC9, hT9, _, hm9⟩ :=
              ca_alloc_temp_chain_step (m := m9) ha9 hE8 he9 hC8 hT8 hr9
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a9, _, ha9, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm9, ?_⟩
            dsimp only; intro qP a10 m10 ha10 he10 hr10
            obtain ⟨dQ, hE10, hC10, hT10, _, hm10⟩ :=
              ca_alloc_temp_chain_step (m := m10) ha10 hE9 he10 hC9 hT9 hr10
            refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
            refine ⟨a10, _, ha10, by rw [hcapNat]; omega, by rw [hcapNat]; omega, hm10, ?_⟩
            dsimp only; intro tmpP a11 m11 ha11 he11 hr11
            obtain ⟨dTmp, hE11, hC11, hT11, _, hm11⟩ :=
              ca_alloc_temp_chain_step (m := m11) ha11 hE10 he11 hC10 hT10 hr11
            refine wp_join_state0 (α := Unit) (fun _ mf => mf = m11)
              (fun _ _ mf hmf => by
                subst hmf
                have hmD := hT11 (m' := mf) (by framecalc using hm11)
                obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := a11) (m := mf)
                  (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                    WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
                    Eq mR)
                  ha11 hE11.1 hE11.2.1 hE11.2.2.1 hC11 (by framecalc using hmD)
                have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆
                           WithDom (FmpqPolySlotCap g allocG) dG ⋆
                    WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR)
                    (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
                  unfold CaPolyCtxPtrs; framecalc using hmRel
                wp_unfold
                exact ⟨hstT, (hQ 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
                  (qp_eq_to_R hRmR (by framecalc using hC :
                    (_ ⋆ Eq mR) (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))))⟩)
              (fun Jaf hJaf => ?_)
            wp_unfold
            fbranch _hr0z hr0n; · exact hJaf () m11 rfl
            fbranch _hr1z hr1n; · exact hJaf () m11 rfl
            fbranch _hr2z hr2n; · exact hJaf () m11 rfl
            fbranch _hs0z hs0n; · exact hJaf () m11 rfl
            fbranch _hs1z hs1n; · exact hJaf () m11 rfl
            fbranch _hs2z hs2n; · exact hJaf () m11 rfl
            fbranch _ht0z ht0n; · exact hJaf () m11 rfl
            fbranch _ht1z ht1n; · exact hJaf () m11 rfl
            fbranch _ht2z ht2n; · exact hJaf () m11 rfl
            fbranch _hqz hqn; · exact hJaf () m11 rfl
            fbranch _htmpz htmpn; · exact hJaf () m11 rfl
            have hr0n' : r0 ≠ 0#64 := hr0n
            have hr1n' : r1 ≠ 0#64 := hr1n
            have hr2n' : r2 ≠ 0#64 := hr2n
            have hs0n' : s0 ≠ 0#64 := hs0n
            have hs1n' : s1 ≠ 0#64 := hs1n
            have hs2n' : s2 ≠ 0#64 := hs2n
            have ht0n' : t0 ≠ 0#64 := ht0n
            have ht1n' : t1 ≠ 0#64 := ht1n
            have ht2n' : t2 ≠ 0#64 := ht2n
            have hqn' : qP ≠ 0#64 := hqn; have htmpn' : tmpP ≠ 0#64 := htmpn
            simp only [hr0n', hr1n', hr2n', hs0n', hs1n', hs2n', ht0n', ht1n', ht2n', hqn', htmpn',
              ↓reduceIte, hcapNat] at hm11
            have hcovAll : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
                (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2t k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
                inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (a11.top - ar.top) k := fun k => by
              have := hC11 k; grind
            exact ca_xgcd_init_loop_wp hZero hOne hSet hSetCa hCan hDivrem hMul hSub hScale
              (cap := cap) (m11 := m11) hgNe hsNe hqn' hr2n' hRmR hrA hrB hwf ha11 hE11
              hAnorm hBnorm hAne hBne (by dsimp only [cap]; rw [hPlA, hPlB]) hFitG hFitS hcovAll
              (by dsimp only [Rf] at hm11; framecalc using hm11) hQ (fun {mf} hmf => by
                have hmf' : (FlintArenaAt arena a11 ⋆
                    ((if tmpP = 0#64 then emp else WithDom (FmpqPolySlotCap tmpP cap) dTmp) ⋆
                     ((if qP = 0#64 then emp else WithDom (FmpqPolySlotCap qP cap) dQ) ⋆
                     ((if t2 = 0#64 then emp else WithDom (FmpqPolySlotCap t2 cap) dT2) ⋆
                     ((if t1 = 0#64 then emp else WithDom (FmpqPolySlotCap t1 cap) dT1) ⋆
                     ((if t0 = 0#64 then emp else WithDom (FmpqPolySlotCap t0 cap) dT0) ⋆
                     ((if s2 = 0#64 then emp else WithDom (FmpqPolySlotCap s2 cap) dS2t) ⋆
                     ((if s1 = 0#64 then emp else WithDom (FmpqPolySlotCap s1 cap) dS1) ⋆
                     ((if s0 = 0#64 then emp else WithDom (FmpqPolySlotCap s0 cap) dS0) ⋆
                     ((if r2 = 0#64 then emp else WithDom (FmpqPolySlotCap r2 cap) dR2) ⋆
                     ((if r1 = 0#64 then emp else WithDom (FmpqPolySlotCap r1 cap) dR1) ⋆
                     ((if r0 = 0#64 then emp else WithDom (FmpqPolySlotCap r0 cap) dR0) ⋆ emp)
                     )))))))))) ⋆ Rf) mf := by
                  simp only [hr0n', hr1n', hr2n', hs0n', hs1n', hs2n', ht0n', ht1n', ht2n',
                    hqn', htmpn', ↓reduceIte]; dsimp only [Rf]; framecalc using hmf
                rw [← hcapNat] at hmf'
                have hmD := hT11 (m' := mf) (by framecalc using hmf')
                obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := a11) (m := mf)
                  (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                    WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
                    Eq mR)
                  ha11 hE11.1 hE11.2.1 hE11.2.2.1 hC11 (by framecalc using hmD)
                have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆
                           WithDom (FmpqPolySlotCap g allocG) dG ⋆
                    WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR)
                    (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
                  unfold CaPolyCtxPtrs; framecalc using hmRel
                exact ⟨hstT, (hQ 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
                  (qp_eq_to_R hRmR (by framecalc using hC :
                    (_ ⋆ Eq mR) (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))))⟩)
          · fbranch htNz _ht0; · exact absurd htNz (by decide)
            exact hJft () mf2 rfl
        · fbranch _hsNz hs0
          · have hU := qp_ctxPtrs_unpack
              (by framecalc using hmf1 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) mf1)
            obtain ⟨cS0, hdS0, nS0, wsS0, hnS0, hwsS0L, hltS0, hdS0', hflatS⟩ :=
              fmpqPolySlotCap_withDom_unpack
                (by framecalc using hU : (WithDom (FmpqPolySlotCap s allocS) dS ⋆ _) mf1)
            have hbufS : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mf1 :=
              fmpqPolyBufAt_withDom_pack (by omega) (by omega) (by simpa [hwsS0L] using hdS0')
                (by rw [hwsS0L]; framecalc using hflatS)
            have hlb1N : (BitVec.ofNat 64 csB.length + 1).toNat = csB.length + 1 := by
              rw [BitVec.toNat_add, hlbNat, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            wp_unfold; refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
            refine ⟨ar, nS0, hdS0, wsS0, dS, _, harWf, by framecalc using hbufS, ?_⟩
            dsimp only; intro _ ar2 wsS2 dS2 mf2 _ _ _ _ hNoR
            obtain ⟨h1, h2, h3⟩ := hNoR (by rw [hlb1N, hwsS0L]; omega); rw [h1, h2, h3]
            constructor
            · intro _ _ _ _ hmf2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                (by framecalc using hmf2 : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mf2)
              rw [hwsS0L] at hsl
              have hC := qp_ctxPtrs_pack (by framecalc using hsl :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FlintArenaAt arena ar ⋆ _) mf2)
              exact hJfs () mf2 (by framecalc using hC)
            · intro _ _ _ hmf2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                (by framecalc using hmf2 : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mf2)
              rw [hwsS0L] at hsl
              have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆
                         WithDom (FmpqPolySlotCap g allocG) dG ⋆
                  WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf2 := by
                unfold CaPolyCtxPtrs; framecalc using hsl
              exact (hQ 0#64 st mf2 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
                (qp_eq_to_R hRmR (by framecalc using hC : (_ ⋆ Eq mR) mf2))
          · exact absurd hs0 hsNe
      · fbranch _hgNz hg0
        · obtain ⟨cG0, hdG0, nG0, wsG0, hnG0, hwsG0L, hltG0, hdG0', hflatG⟩ :=
            fmpqPolySlotCap_withDom_unpack (by framecalc using hctxFlat :
              (WithDom (FmpqPolySlotCap g allocG) dG ⋆ _) m1)
          have hbufG : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) m1 :=
            fmpqPolyBufAt_withDom_pack (by omega) (by omega) (by simpa [hwsG0L] using hdG0')
              (by rw [hwsG0L]; framecalc using hflatG)
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar, nG0, hdG0, wsG0, dG, _, harWf, by framecalc using hbufG, ?_⟩
          dsimp only; intro _ ar1 wsG1 dG1 mf1 _ _ _ _ hNoR
          obtain ⟨h1, h2, h3⟩ := hNoR (by rw [hminEq, hminDef, hwsG0L]; omega); rw [h1, h2, h3]
          constructor
          · intro _ _ _ _ hmf1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
              (by framecalc using hmf1 : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) mf1)
            rw [hwsG0L] at hsl
            have hC := qp_ctxPtrs_pack (by framecalc using hsl :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FlintArenaAt arena ar ⋆ _) mf1)
            exact hJfg () mf1 (by framecalc using hC)
          · intro _ _ _ hmf1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
              (by framecalc using hmf1 : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) mf1)
            rw [hwsG0L] at hsl
            have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
                WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf1 := by
              unfold CaPolyCtxPtrs; framecalc using hsl
            exact (hQ 0#64 st mf1 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
              (qp_eq_to_R hRmR (by framecalc using hC : (_ ⋆ Eq mR) mf1))
        · exact absurd hg0 hgNe
    · fbranch hlt hge
      · rw [hlaNat, hlbNat] at hlt
        exact hJmn _ _ ⟨rfl, by dsimp only [Arg.val]; rw [hlaNat]; omega⟩
      · rw [hlaNat, hlbNat] at hge
        exact hJmn _ _ ⟨rfl, by dsimp only [Arg.val]; rw [hlbNat]; omega⟩
  · fbranch hla0 _hlaNz; · exact absurd hla0 hlaNe
    exact hJ0 () m rfl

/-- `fmpq_poly_invmod(ctx, res, a, b) -> {0, 1}` (`CaDeps.fmpqPolyInvmodSpec`, unconditional). -/
theorem fmpq_poly_invmod_ca_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hXgcd : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdInvmodReadsSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapReadsSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyInvmodSpec xs m Q X → Func.wp Γ fmpq_poly_invmod.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwf, harWf, hBne, hm, hQ⟩
  obtain ⟨mH, mR, hmU, hdHR, hH, hrA, hrB, hRmR⟩ := sep_iff.mp hm
  have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mH, mR, hmU, hdHR, hH, rfl⟩
  obtain ⟨dRes, hmD⟩ := withDom_intro
    (by framecalc using hmEq : (FmpqPolySlot res ⋆ _) m)
  obtain ⟨allocR, hmCap⟩ := qp_slot_withDom_to_cap hmD
  obtain ⟨csA, da, _, _, _, _, _, _, hPA, hPlA, hltA, _, _, _, hldLA, _⟩ := qp_reads_unpack hrA
  obtain ⟨csB, db, _, _, _, _, _, _, hPB, hPlB, hltB, _, _, _, hldLB, _⟩ := qp_reads_unpack hrB
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNe : BitVec.ofNat 64 csB.length ≠ 0#64 := fun h =>
    hBne (List.eq_nil_of_length_eq_zero (by
      have := bv64_eq_zero_toNat h; rw [hlbNat] at this; omega))
  dsimp only [Func.wp, fmpq_poly_invmod, fmpq_poly_invmod_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 csB.length, qp_eq_loadVal hldLB (by framecalc using hmCap : (_ ⋆
    Eq mR) m), ?_⟩
  fbranch hlb0 _hlbNz; · exact absurd hlb0 hlbNe
  refine ⟨BitVec.ofNat 64 csB.length, qp_eq_loadVal hldLB (by framecalc using hmCap : (_ ⋆
    Eq mR) m), ?_⟩
  fbranch hlb1 hlbGt1
  · have hB1 : B.length = 1 := by
      have := congrArg BitVec.toNat hlb1; rw [hlbNat] at this; rw [hPlB]; exact this
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, allocR, dRes, _, hwf, by framecalc using hmCap, ?_⟩
    dsimp only; intro m1 hm1; wp_unfold
    have h1 := qp_withDom_atCap_to_at
      (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st res qPolyZero allocR) dRes ⋆ _) m1)
    exact (hQ 1#64 st ar qPolyZero m1 (Or.inr rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).1 rfl
      (fun z hz => False.elim (ca_invmod_deg0_vacuous hBnorm hB1 z hz))
      (qp_eq_to_R hRmR (by framecalc using h1 : (_ ⋆ Eq mR) m1))
  refine ⟨BitVec.ofNat 64 csA.length, qp_eq_loadVal hldLA (by framecalc using hmCap : (_ ⋆
    Eq mR) m), ?_⟩
  fbranch hla0 hlaNz
  · exact (hQ 0#64 st ar [] m (Or.inl rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).2 rfl
      (qp_eq_to_R hRmR hmEq)
  have hBgt1 : 1 < B.length := by
    have h0 : csB.length ≠ 0 := fun h => hlbNe (by rw [h])
    have h1 : csB.length ≠ 1 := fun h => hlbGt1 (by rw [h]; rfl)
    omega
  have hAne : A ≠ [] := fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl)
  have hmCtx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res allocR) dRes ⋆ Eq mR) m := by
    unfold CaPolyCtxPtrs at hmCap; framecalc using hmCap
  obtain ⟨cR0, hdR0, nR0, wsR0, hnR0, hwsR0L, hltR0, hdR0', hflatR⟩ :=
    fmpqPolySlotCap_withDom_unpack
      (by framecalc using hmCtx : (WithDom (FmpqPolySlotCap res allocR) dRes ⋆ _) m)
  have hbufR : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR0) dRes ⋆ _) m :=
    fmpqPolyBufAt_withDom_pack (by omega) (by omega) (by simpa [hwsR0L] using hdR0')
      (by rw [hwsR0L]; framecalc using hflatR)
  refine ⟨arena, loadVal_cell64 (by framecalc using hmCtx),
    BitVec.ofNat 64 csB.length, qp_eq_loadVal hldLB (by framecalc using hmCap : (_ ⋆ Eq mR) m), ?_⟩
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, nR0, hdR0, wsR0, dRes, _, harWf, by framecalc using hbufR, ?_⟩
  dsimp only; intro _ ar1 wsR1 dR1 mFit _ har1 hExt1 _ _
  constructor
  · intro _ _ hgeLb _ hmFit; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hlbNat] at hgeLb
    have hslot1 := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
      (by framecalc using hmFit : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR1) dR1 ⋆ _) mFit)
    have hldTop : loadVal mFit i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hslot1; framecalc using hslot1)
    refine ⟨BitVec.ofNat 64 ar1.top, hldTop, ?_⟩
    have hEnter := arena_enter_frame (by framecalc using hslot1 : (FlintArenaAt arena ar1 ⋆ _) mFit)
    let Rf : Mem 64 → Prop := MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ Eq mR
    have hE0 : (FlintArenaAt arena ar1.clearRetired ⋆ (emp ⋆ Rf)) mFit := by
      dsimp only [Rf]; framecalc using hEnter
    have hT0 : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
        (emp ⋆ R') m' → (MemDom (fun _ => False) ⋆ R') m' := fun h => by rw [memDom_empty]; exact h
    have hC0 : ∀ k, ((False : Prop) ∨ ar1.clearRetired.retired k) ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (ar1.clearRetired.top - ar1.top) k :=
          fun k => by
      simp [ArenaState.clearRetired, inRange]
    have hlb1N : (BitVec.ofNat 64 csB.length + 1).toNat = csB.length + 1 := by
      rw [BitVec.toNat_add, hlbNat, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
    refine ⟨ar1.clearRetired, emp ⋆
      Rf, ArenaState.Wf.clearRetired har1, by omega, by omega, hE0, ?_⟩
    dsimp only; intro gP arT1 m2 harT1 hExt01 hgRes
    obtain ⟨dG, hE1, hC1, hT1, _, hm2⟩ :=
      ca_alloc_temp_chain_step (m := m2) harT1 (ArenaState.Extends.refl _) hExt01 hC0 hT0 hgRes
    wp_unfold; refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
    refine ⟨arT1, _, harT1, by rw [hlb1N]; omega, by rw [hlb1N]; omega, hm2, ?_⟩
    dsimp only; intro sP arT2 m3 harT2 hExt12 hsRes
    obtain ⟨dS, hE2, hC2, hT2, _, hm3⟩ :=
      ca_alloc_temp_chain_step (m := m3) harT2 hE1 hExt12 hC1 hT1 hsRes
    have hFailRel : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
        (FlintArenaAt arena arT2 ⋆ MemDom ar1.retired ⋆ cell64 ctx pool ⋆
         cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
         WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆
         WithDom (FmpqPolySlotCap gP csB.length) dG ⋆
         WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ Eq mR) mF →
        storeOk mF i64 (arena + 8#64) ∧
        Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
      intro stF mF hwfF hExtF hmF
      have hgm := withDom_toMemDom
        (by framecalc using hmF : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mF)
      have hsm := withDom_toMemDom
        (by framecalc using hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mF)
      have hmM := memDom_merge (by framecalc using hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mF)
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
        (dDead := fun k => dG k ∨ dS k) (m := mF) harT2 hE2.1 hE2.2.1 hE2.2.2.1
        (fun k => by have := hC2 k; grind) (by framecalc using hmM)
      have hsl := sep_mono (P' := FmpqPolySlot res) (fun _ h => fmpqPolySlotCap_to_slot h)
        (withDom_elim (by framecalc using hmRel : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆
          _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      have hC : (CaPolyCtxPtrs ctx pool arena stF ar1 ⋆ FmpqPolySlot res ⋆ Eq mR)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
        unfold CaPolyCtxPtrs; framecalc using hsl
      exact ⟨hstT, (hQ 0#64 stF ar1 [] _ (Or.inl rfl) ⟨hwfF, hExtF, har1, hExt1⟩).2 rfl
        (qp_eq_to_R hRmR (by framecalc using hC :
          (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))⟩
    refine wp_join_state0 (α := Unit) (fun _ mf => mf = m3)
      (fun _ _ mf hmf => by
        subst hmf
        have hmD := hT2 (m' := mf) (by framecalc using hm3)
        obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2) (m := mf)
          (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
            WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ Eq mR)
          harT2 hE2.1 hE2.2.1 hE2.2.2.1 hC2 (by framecalc using hmD)
        have hsl := sep_mono (P' := FmpqPolySlot res) (fun _ h => fmpqPolySlotCap_to_slot h)
          (withDom_elim (by framecalc using hmRel : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆
            _)
            (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
        have hC : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆ FmpqPolySlot res ⋆ Eq mR)
            (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
          unfold CaPolyCtxPtrs; framecalc using hsl
        wp_unfold; exact ⟨hstT, (hQ 0#64 st ar1 [] _ (Or.inl rfl)
          ⟨hwf, PoolState.Extends.refl st, har1, hExt1⟩).2 rfl
          (qp_eq_to_R hRmR (by framecalc using hC :
            (_ ⋆ Eq mR) (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))⟩)
      (fun Jaf hJaf => ?_)
    wp_unfold
    fbranch _hg0 hgNe; · exact hJaf () m3 rfl
    fbranch _hs0 hsNe; · exact hJaf () m3 rfl
    have hgNe' : gP ≠ 0#64 := hgNe; have hsNe' : sP ≠ 0#64 := hsNe
    simp only [hgNe', hsNe', ↓reduceIte, hlbNat, hlb1N] at hm3
    -- Call xgcd(ctx, gP, sP, 0, a, b)
    have hm3X : (CaPolyCtxPtrs ctx pool arena st arT2 ⋆ WithDom (FmpqPolySlotCap gP csB.length) dG ⋆
        WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆
        (fun mX => FmpqPolyReads st mX a A ∧ FmpqPolyReads st mX b B ∧
          (MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ Eq mR) mX)) m3 := by
      have h1 : ((CaPolyCtxPtrs ctx pool arena st arT2 ⋆
                  WithDom (FmpqPolySlotCap gP csB.length) dG ⋆
          WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS) ⋆
          ((MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1) ⋆ Eq mR)) m3 := by
        unfold CaPolyCtxPtrs; dsimp only [Rf] at hm3; framecalc using hm3
      rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
      rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
      exact sep_iff.mpr ⟨mA, mC.union mR, rfl, hd, hA',
        ⟨FmpqPolyReads.mono_mem memSub_union_right hrA,
         FmpqPolyReads.mono_mem memSub_union_right hrB,
         by have := sep_iff.mpr ⟨mC, mR, rfl, hdC, hC, rfl⟩; framecalc using this⟩⟩
    refine wp_call_spec hXgcd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st, arT2, A, B, csB.length, csB.length + 1, dG, dS, _,
      rfl, hgNe', hsNe', hwf, harT2, hAne, hBne, by omega, by omega, hm3X, ?_⟩
    dsimp only; intro _ stX mX _ hwfX hExt0X
    constructor
    · intro _ G S T hxgcd hmX; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine wp_join_state0 (α := Unit) (fun _ mf => mf = mX)
        (fun _ _ mf hmf => by
          subst hmf
          have h1 := qp_xgcd_atCap_to_slot
            (by framecalc using hmX : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mf)
          have h2 := qp_xgcd_atCap_to_slot
            (by framecalc using h1 : (WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ _) mf)
          obtain ⟨hstT, hret⟩ := hFailRel (mF := mf) hwfX hExt0X
            (by unfold CaPolyCtxPtrs at h2; framecalc using h2)
          wp_unfold; exact ⟨hstT, hret⟩)
        (fun Jng hJng => ?_)
      obtain ⟨csG, denG, cG, hdG, hsG, tailG, _, _, _, _, hPG, _, hlenG, _, hltG,
        hdenGL, hddG, _, hflatG⟩ := fmpqPolyAtCap_withDom_unpack
          (by framecalc using hmX : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mX)
      have hmXU := qp_ctxPtrs_unpack
        (by unfold CaPolyCtxPtrs at hmX; unfold FlintPolyCtxPtrs; framecalc using hmX :
          (FlintPolyCtxPtrs ctx pool arena stX arT2 ⋆ _) mX)
      wp_unfold; refine ⟨BitVec.ofNat 64 csG.length, loadVal_cell64 (by framecalc using hflatG), ?_⟩
      fbranch _hglNe1 hglEq1; · exact hJng () mX rfl
      have hcsGL1 : csG.length = 1 := by
        have := congrArg BitVec.toNat hglEq1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      have h0lt : 0 < (hsG ++ tailG).length := by rw [List.length_append, hlenG, hcsGL1]; omega
      let hG0 := (hsG ++ tailG)[0]'h0lt
      have hG0Den : BigInt.Denotes stX hG0 (csG.getD 0 0) := by
        dsimp only [hG0]; rw [List.getElem_append_left (by omega), list_getD_lt (by omega)]
        exact BigIntListDenotes.getElem hdenGL 0 (by omega) (by omega)
      refine ⟨pool, loadVal_cell64 (by framecalc using hmXU),
        cG, loadVal_cell64 (by framecalc using hflatG),
        hG0, qp_array64_load_idx (i := 0#64) h0lt (by framecalc using hflatG), ?_⟩
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stX, csG.getD 0 0, 1, _, hwfX, hG0Den, BigInt.Denotes.one stX,
        by framecalc using hmXU, ?_⟩
      dsimp only; fbranch _hc0Ne hc0Eq; · exact hJng () mX rfl
      have hc0Val : csG.getD 0 0 = 1 := ca_int_eq_of_cmpInt64_eq_zero hc0Eq
      wp_unfold; refine ⟨pool, loadVal_cell64 (by framecalc using hmXU),
        hdG, loadVal_cell64 (by framecalc using hflatG), ?_⟩
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stX, (denG : Int), 1, _, hwfX, hddG, BigInt.Denotes.one stX,
        by framecalc using hmXU, ?_⟩
      dsimp only; fbranch _hdNe hdEq; · exact hJng () mX rfl
      have hdVal : (denG : Int) = 1 := ca_int_eq_of_cmpInt64_eq_zero hdEq
      have hG1 : G = qPolyOne := ca_invmod_g_is_one hcsGL1 hc0Val hdVal hPG
      -- Call rem(ctx, res, sP, b) via fmpqPolyRemCapReadsSpec
      have hneRS : res ≠ sP := qp_xgcd_slot_at_ne (m := mX) (by framecalc using hmX)
      have hmRem : (CaPolyCtxPtrs ctx pool arena stX arT2 ⋆
          (if res = sP then WithDom (FmpqPolyAtCap stX res S wsR1.length) dR1
           else WithDom (FmpqPolySlotCap res wsR1.length) dR1) ⋆
          (fun mY => (res ≠ sP → FmpqPolyReads stX mY sP S) ∧ FmpqPolyReads stX mY b B ∧
            (MemDom ar1.retired ⋆ WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆
             WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ Eq mR) mY)) mX := by
        simp only [show (res = sP) ↔ False from iff_false_intro hneRS, ↓reduceIte]
        have h1 : ((CaPolyCtxPtrs ctx pool arena stX arT2 ⋆
            WithDom (FmpqPolySlotCap res wsR1.length) dR1) ⋆
            ((WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆
              (MemDom ar1.retired ⋆ WithDom (FmpqPolyAtCap stX gP G csB.length) dG)) ⋆
               Eq mR)) mX := by
          framecalc using hmX
        rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
        rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
        rcases sep_iff.mp hC with ⟨mS, mG, rfl, hdSG, hS, hG'⟩
        have hrS : FmpqPolyReads stX ((mS.union mG).union mR) sP S :=
          ⟨mS, memSub_trans (memSub_union_left hdSG) (memSub_union_left hdC),
           fmpqPolyAtCap_to_at hS.1⟩
        have hrB' : FmpqPolyReads stX ((mS.union mG).union mR) b B :=
          FmpqPolyReads.mono_mem memSub_union_right (FmpqPolyReads.mono hExt0X hrB)
        refine sep_iff.mpr ⟨mA, (mS.union mG).union mR, rfl, hd, hA', ⟨fun _ => hrS, hrB', ?_⟩⟩
        have hCR := sep_iff.mpr
          ⟨mS.union mG, mR, rfl, hdC, sep_iff.mpr ⟨mS, mG, rfl, hdSG, hS, hG'⟩, rfl⟩
        framecalc using hCR
      refine wp_call_spec hRem ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stX, arT2, S, B, wsR1.length, dR1, _, hwfX, harT2, hBne,
        hmRem, ?_⟩
      dsimp only; intro _ stF arF alRF dRF Inv mF _ hStepF _ hNoRR
      have hExt0F := PoolState.Extends.trans hExt0X hStepF.2.1
      obtain ⟨h1, h2, h3⟩ := hNoRR (by split <;> omega); rw [h1, h2, h3]
      constructor
      · intro _ ⟨Qp, hdiv⟩ hmF
        have h1 := qp_xgcd_atCap_to_slot
          (by framecalc using hmF : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mF)
        have h2 := qp_xgcd_atCap_to_slot
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ _) mF)
        have hgm := withDom_toMemDom
          (by framecalc using h2 : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mF)
        have hsm := withDom_toMemDom
          (by framecalc using hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mF)
        have hmM := memDom_merge (by framecalc using hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mF)
        obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
          (dDead := fun k => dG k ∨ dS k) (m := mF) harT2 hE2.1 hE2.2.1 hE2.2.2.1
          (fun k => by have := hC2 k; grind) (by unfold CaPolyCtxPtrs at hmM; framecalc using hmM)
        have hAt := qp_withDom_atCap_to_at (by framecalc using hmRel :
          (WithDom (FmpqPolyAtCap stF res Inv wsR1.length) dR1 ⋆ _)
            (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
        have hC : (CaPolyCtxPtrs ctx pool arena stF ar1 ⋆ FmpqPolyAt stF res Inv ⋆ Eq mR)
            (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
          unfold CaPolyCtxPtrs; framecalc using hAt
        wp_unfold; exact ⟨hstT, (hQ 1#64 stF ar1 Inv _ (Or.inr rfl)
          ⟨hStepF.1, hExt0F, har1, hExt1⟩).1 rfl
          (ca_invmod_eval_mul_one hBnorm (hG1 ▸ hxgcd) hdiv)
          (qp_eq_to_R hRmR (by framecalc using hC :
            (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))⟩
      · intro _ hmF
        have h1 := qp_xgcd_atCap_to_slot
          (by framecalc using hmF : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mF)
        have h2 := qp_xgcd_atCap_to_slot
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ _) mF)
        obtain ⟨hstT, hret⟩ := hFailRel (mF := mF) hStepF.1 hExt0F
          (by unfold CaPolyCtxPtrs at h2; framecalc using h2)
        wp_unfold; exact ⟨hstT, hret⟩
    · intro _ hmX; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      exact hFailRel (mF := mX) hwfX hExt0X (by unfold CaPolyCtxPtrs at hmX; framecalc using hmX)
  · intro _ _ _ hmFit; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hsl := sep_mono (P' := FmpqPolySlot res) (fun _ h => fmpqPolySlotCap_to_slot h)
      (withDom_elim (withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (by framecalc using hmFit : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR0) dRes ⋆ _) mFit)))
    have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res ⋆ Eq mR) mFit := by
      unfold CaPolyCtxPtrs; framecalc using hsl
    exact (hQ 0#64 st ar [] mFit (Or.inl rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).2 rfl
      (qp_eq_to_R hRmR (by framecalc using hC : (_ ⋆ Eq mR) mFit))

/-! ## 2. `#assert_std3` Soundness Checks (All `12` `CaDeps` Deliverables + Helpers) -/

#assert_std3 fmpqPolyCanon_le_ca
#assert_std3 fmpqPolyZero_le_ca
#assert_std3 fmpqPolyOne_le_ca
#assert_std3 fmpq_poly_equal_ca_wp
#assert_std3 fmpq_poly_set_ca_full_wp
#assert_std3 fmpq_poly_set_ca_wp
#assert_std3 fmpq_poly_make_monic_ca_wp
#assert_std3 fmpq_poly_neg_ca_wp
#assert_std3 fmpq_poly_add_ca_wp
#assert_std3 fmpq_poly_sub_ca_wp
#assert_std3 fmpq_poly_mul_ca_wp
#assert_std3 fmpq_poly_divrem_nullq_ca_wp
#assert_std3 fmpq_poly_rem_cap_reads_wp
#assert_std3 fmpq_poly_rem_ca_wp
#assert_std3 fmpq_poly_xgcd_invmod_reads_wp
#assert_std3 fmpq_poly_invmod_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
