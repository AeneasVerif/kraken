/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Proofs
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.BvpPoly
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega
/-!
# Shared BV Polynomial (`StepOp.subBvp` `0x0085`) WP Proofs Part 1 (`Cpc.CheckCore.Proofs.Sub.Bvp1`)
Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for the first 3 BvPoly C0 functions in `Cpc.CheckCore.Src.SubBvpLrat`
(and re-exports the 3 polynomial/SOP checkers from `Sub.BvpPoly`):
`cpc_bv_neg_poly_acc_wp`, `cpc_bv_read_monom_wp`, `cpc_bv_accum_expr_wp`,
`cpc_bv_check_poly_match_wp`, `cpc_bv_check_diff_eq_wp`, `cpc_bv_check_sop_wp`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.FC.RegionBytes
  LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
  LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.GrindCheckers
  LeanQbe.T.Examples.GrindCheckers.BvPoly LeanQbe.T.Examples.Cpc.CheckCore.Src
  LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat LeanQbe.T.Examples.Cpc.CheckCore.Spec
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
  LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
local macro "rlen" : term => `(by rw [CpcNodeRec.toBytes_length]; decide)
local macro "c0s" : tactic => `(tactic| (try c0_hstraight))
local macro "c0f" : tactic => `(tactic| c0_hfast_nobound)
local macro "c0fg" : tactic => `(tactic| c0_hfast_nogrp_nobound)
local macro "c0call " h:ident : tactic =>
  `(tactic| ((try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $h))
local macro "wjz0 " e:term:max k:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact $e) $k)
local macro "wjz0f " e:term:max k:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact $e) $k)
private theorem wp_ld64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64
    → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (8 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i64 a k) m :=
    by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm
private theorem getD_set_eq {α : Type} {xs : List α} {i : Nat} {v d : α} (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
private theorem getD_set_ne {α : Type} {xs : List α} {i j : Nat} {v d : α} (hne : j ≠ i) : (xs.set i
    v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
private theorem hiMask_lane (k : Nat) (hk : k < 8) : ((1#64 <<< (8 * k)) &&& monomHiMask) = 0#64 :=
    by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem bLane_unit (k j : Nat) (hk : k < 8) (hj : j < 8) : byteLane (1#64 <<< (8 * k)) j =
    if j = k then 1 else 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem evHalf_unit {w : Nat} (k : Nat) (hk : k < 8) (env : Nat → BitVec w) (base : Nat) :
    evalHalf (1#64 <<< (8 * k)) env base = env (base + k) := by
  unfold evalHalf
  rw [bLane_unit k 0 hk (by omega), bLane_unit k 1 hk (by omega), bLane_unit k 2 hk (by omega),
    bLane_unit k 3 hk (by omega), bLane_unit k 4 hk (by omega), bLane_unit k 5 hk (by omega),
    bLane_unit k 6 hk (by omega), bLane_unit k 7 hk (by omega)]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bvPow]
private theorem evMon_lo {w v : Nat} (hv : v < 8) {m0 m1 : BitVec 64} (hval : monomValid m0 m1) (env
    : Nat → BitVec w) : evalMonom (m0 + (1#64 <<< (8 * v))) m1 env = evalMonom m0 m1 env * env v :=
    by
  have hu : monomValid (1#64 <<< (8 * v)) 0#64 := ⟨hiMask_lane v hv, by decide⟩
  have h1 := evalMonom_add m0 m1 (1#64 <<< (8 * v)) 0#64 hval hu env
  rw [BitVec.add_zero] at h1; rw [h1]; unfold evalMonom
  rw [evHalf_unit v hv env 0, evalHalf_zero, Nat.zero_add, BitVec.mul_one]
private theorem evMon_hi {w v : Nat} (hv1 : 8 ≤ v) (hv2 : v < 16) {m0 m1 : BitVec 64} (hval :
    monomValid m0 m1) (env : Nat → BitVec w) : evalMonom m0 (m1 + (1#64 <<< (8 * (v - 8)))) env =
    evalMonom m0 m1 env * env v := by
  have hu : monomValid 0#64 (1#64 <<< (8 * (v - 8))) :=
    ⟨by decide, hiMask_lane (v - 8) (by omega)⟩
  have h1 := evalMonom_add m0 m1 0#64 (1#64 <<< (8 * (v - 8))) hval hu env
  rw [BitVec.add_zero] at h1; rw [h1]; unfold evalMonom
  rw [evalHalf_zero, evHalf_unit (v - 8) (by omega) env 8,
    show 8 + (v - 8) = v by omega, BitVec.one_mul]
private theorem evPoly_neg {w : Nat} (hw : w ≤ 64) (env : Nat → BitVec w) (poly : List BvTerm) :
    evalPoly env (poly.map fun t => ⟨0#64 - t.coeff, t.m0, t.m1⟩) = -evalPoly env poly := by
  induction poly with
  | nil => simp [evalPoly]
  | cons t ts ih =>
    simp only [List.map_cons, evalPoly, ih]; unfold evalTerm
    have hneg : (0#64 - t.coeff).truncate w = -(t.coeff.truncate w) := by
      have h0 : (0#64 - t.coeff + t.coeff).truncate w = 0#w := by
        rw [BitVec.sub_add_cancel, truncate_zero]
      rw [truncate_add hw] at h0; have h1 := congrArg (· + -(t.coeff.truncate w)) h0
      rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero,
        BitVec.zero_add] at h1; exact h1
    rw [hneg, BitVec.neg_mul, ← BitVec.sub_eq_add_neg, ← BitVec.neg_add]
private theorem ts_wr_snoc (ws : List (BitVec 64)) (cap len : Nat) (c m0 m1 : BitVec 64) (hlenLt :
    len < cap) (hwsLen : 3 * cap ≤ ws.length) : termsSlice (((ws.set len c).set (cap + len) m0).set
    (2 * cap + len) m1) cap 0 (len + 1) = termsSlice ws cap 0 len ++ [⟨c, m0, m1⟩] := by
  have hsnoc : ∀ n, termsSlice (((ws.set len c).set (cap + len) m0).set (2 * cap + len) m1) cap 0 (n
    + 1) = termsSlice (((ws.set len c).set (cap + len) m0).set (2 * cap + len) m1) cap 0 n ++
    [termAt (((ws.set len c).set (cap + len) m0).set (2 * cap + len) m1) cap n] :=
    fun n => by simp [termsSlice, List.range_succ]
  rw [hsnoc]; congr 1
  · unfold termsSlice; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    unfold termAt; rw [Nat.zero_add, getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne
      (by omega), getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  · congr 1; unfold termAt
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq (by omega), getD_set_ne
      (by omega), getD_set_eq (by simp; omega), getD_set_eq (by simp; omega)]
private theorem bv_parsePolyAt_elim {ws : List (BitVec 64)} {poly : List BvTerm}
    (h : parsePolyAt ws 0 = some (poly, ws.length)) :
    0 < ws.length ∧ let nt := (ws.getD 0 0#64).toNat
    nt ≤ 0x10000000 ∧ ws.length = 1 + 3 * nt ∧ poly.length = nt ∧
    ∀ j < nt, poly[j]? = some ⟨ws.getD (1 + 3 * j) 0#64, ws.getD (2 + 3 * j) 0#64,
      ws.getD (3 + 3 * j) 0#64⟩ := by
  unfold parsePolyAt at h; split at h
  · rename_i hpos; dsimp only at h; split at h
    · rename_i hok; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hpoly, hlen⟩
      have hdtLen : ∀ pos k, (decodeTermsAt ws pos k).length = k := by
        intro pos k; induction k generalizing pos with
        | zero => rfl | succ k ih => simp [decodeTermsAt, ih]
      have hdtGet : ∀ pos k j, j < k → (decodeTermsAt ws pos k)[j]? = some ⟨ws.getD (pos + 3 * j)
        0#64, ws.getD (pos + 3 * j + 1) 0#64,
            ws.getD (pos + 3 * j + 2) 0#64⟩ := by intro pos k; induction k generalizing pos with
        | zero => intro _ hj; omega
        | succ k ih =>
          intro j hj; cases j with
          | zero => simp [decodeTermsAt]
          | succ j =>
            simp only [decodeTermsAt, List.getElem?_cons_succ, ih (pos + 3) j (by omega)]
            congr 2 <;> exact congrArg (ws.getD · 0#64) (by omega)
      refine ⟨hpos, hok.1, by omega, by rw [← hpoly, hdtLen], fun j hj => ?_⟩
      rw [← hpoly, hdtGet 1 _ j hj]; congr 2 <;> exact congrArg (ws.getD · 0#64) (by omega)
    · cases h
  · cases h
private theorem litLimbs_le (lits : Array UInt64) :
    ∀ (cnt off : Nat), off + cnt ≤ lits.size → ∃ limbs, extractLitLimbs? lits off cnt = some limbs ∧
      (cnt = 0 → limbs = []) ∧ (0 < cnt → ∀ h : off < lits.size, limbsToNat limbs % 2 ^ 64 =
      (lits[off]'h).toNat)
  | 0, _, _ => ⟨[], rfl, fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, off, hbnd => by
    have hoff : off < lits.size := by omega
    rcases litLimbs_le lits k (off + 1) (by omega) with ⟨rest, hrec, _, _⟩
    refine ⟨lits[off]'hoff :: rest, ?_, (fun h => by cases h), fun _ _ => ?_⟩
    · unfold extractLitLimbs?; simp [hoff, hrec]
    · unfold limbsToNat; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lits[off]'hoff).toNat_lt]
private theorem vmT_getD {bs : List UInt8} {nVars v : Nat} (hv : v < nVars) : ((auxVmapTids bs 0
    nVars).getD v 0).toNat = (auxRd32 bs (4 * (1 + v))).toNat := by
  unfold auxVmapTids
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv, Option.map_some,
    Option.getD_some, Nat.add_zero, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
private theorem inc_nat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; exact hx)
private theorem acc_idx3 {cB aB : BitVec 64} (hc30 : cB.toNat < 2 ^ 30) (haccLt : aB.toNat <
    cB.toNat) : aB * 8#64 = BitVec.ofNat 64 (8 * aB.toNat) ∧ (cB + aB) * 8#64 = BitVec.ofNat 64 (8 *
    (cB.toNat + aB.toNat)) ∧ ((cB <<< (OfNat.ofNat 1 : Nat)) + aB) * 8#64 = BitVec.ofNat 64 (8 * (2
    * cB.toNat + aB.toNat)) := by
  have ha1 : (cB + aB).toNat = cB.toNat + aB.toNat := bv64_add_toNat (by omega)
  have hs : (cB <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * cB.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change cB.toNat * 2 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ha2 : ((cB <<< (OfNat.ofNat 1 : Nat)) + aB).toNat =
      2 * cB.toNat + aB.toNat := by rw [bv64_add_toNat (by rw [hs]; omega), hs]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [bv64_mul8_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
  · rw [bv64_mul8_toNat_of_lt (by rw [ha1]; omega), ha1, bv64_ofNat_toNat_of_lt (by omega)]
  · rw [bv64_mul8_toNat_of_lt (by rw [ha2]; omega), ha2, bv64_ofNat_toNat_of_lt (by omega)]
private theorem acc_ctx {wfMode : WfMode} {iP iL cP cL wP wL : BitVec 64} {in0 cert : List UInt8} {p
    : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN
    : Array ValidNodeInfo} {st : CpcState} (hctx : RawDagCtx wfMode iP cP in0 cert p rom c aS aSy
    aN) (hstEq : st = mkExpectedCpcState iP iL cP cL wP wL p c st.cur_depth) :
    let d : DagView := ⟨p, c⟩
RawDagFramed true iP in0 cP cert ∧ cP.toNat + cert.length < 2 ^ 64 ∧ d.nNodes < 2 ^ 32 ∧
    rawNodeBound true in0 cert = d.nNodes ∧ st.in0_ptr = iP ∧ st.cert_ptr = cP ∧ st.total_nodes =
    BitVec.ofNat 32 d.nNodes := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _, _, _,
    _, _, _, _, _⟩
  have hdag : RawDagFramed true iP in0 cP cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, hcF, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  refine ⟨hdag, hcF, ?_, ?_, by rw [hstEq]; rfl, by rw [hstEq]; rfl, ?_⟩
  · dsimp [DagView.nNodes]; rw [hnP, hnC]; simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  · unfold rawNodeBound; dsimp [DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC]
  · rw [hstEq]; dsimp [mkExpectedCpcState, DagView.nNodes]; rw [hnP, hnC]
public theorem cpc_bv_neg_poly_acc_wp (Γ : Env) (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) : ∀
    xs m Q X, cpcBvNegPolyAccSpec xs m Q X → Func.wp Γ cpc_bv_neg_poly_acc_body xs m Q X := by
  rintro ⟨pP, soaPtr, cB, acc0Bv, ⟨⟩⟩ m Q X ⟨cP, cert, pO, pWs, aW0, poly, F, hcF, hpP, hpB, hbo,
    hparse, hcP, hc30, hsoa0L, hacc0Le, hsoaFit, hm, hQ⟩
  have hretF : ∀ soaWsC m', soaWsC.length = 3 * cB.toNat → (bytes cP cert ⋆ array (t := i64) soaPtr
    soaWsC ⋆ F) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m' := fun soaWsC m' hL hm' => hQ _ soaWsC m' hL
    hm' (fun h => (h rfl).elim)
  obtain ⟨hwsPos, hntMax, hwsLen, hpolyLen, hpolyGet⟩ := bv_parsePolyAt_elim hparse
  let nt := (pWs.getD 0 0#64).toNat
  have hwsLen' : pWs.length = 1 + 3 * nt := hwsLen; have hpolyLen' : poly.length = nt := hpolyLen
  have hcertM0 : (bytes cP cert ⋆ (array (t := i64) soaPtr aW0 ⋆ F)) m := sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_bv_neg_poly_acc_body; c0s
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux64
  refine ⟨cP, cert, pO, _, hpP, hcF,
    by rw [show (0 : Val i64).toNat = 0 from rfl]; omega, hcertM0, ?_⟩
  dsimp only
  have hrd0 : auxRd64 cert (pO + (0 : Val i64).toNat) = pWs.getD 0 0#64 := by
    simpa using bvp_rd64_cert_bo hbo hwsPos
  rw [hrd0]; c0_hstraight; refine wp_jnz_split'
    (fun _ => by c0fg; exact hretF aW0 m hsoa0L hm) (fun hleCapB => ?_)
  c0_hstraight; refine wp_jnz_split'
    (fun _ => by c0fg; exact hretF aW0 m hsoa0L hm) (fun hleRemB => ?_)
  have hntLeRem : nt ≤ cB.toNat - acc0Bv.toNat := by
    have h : ¬ (cB - acc0Bv).toNat < nt := by
      dsimp [Arg.val] at hleRemB; simpa [BitVec.ult, nt] using hleRemB
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hacc0Le)] at h; exact Nat.le_of_not_lt h
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64]) (fun (aB, jBv, ()) ml =>
      jBv.toNat ≤ nt ∧ aB.toNat = acc0Bv.toNat + jBv.toNat ∧
      ∃ aW : List (BitVec 64), aW.length = 3 * cB.toNat ∧ (bytes cP cert ⋆ array (t := i64) soaPtr
        aW ⋆ F) ml ∧ ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w), evalPoly env (termsSlice aW
        cB.toNat 0 aB.toNat) = evalPoly env (termsSlice aW0 cB.toNat 0 acc0Bv.toNat) + evalPoly env
        ((poly.take jBv.toNat).map fun t => ⟨0#64 - t.coeff, t.m0, t.m1⟩))
    (fun (_, jBv, ()) _ => nt - jBv.toNat)
    (fun J hJ => by
      c0fg
      exact hJ (acc0Bv, 0#64, ()) m ⟨Nat.zero_le _, by simp, aW0, hsoa0L, hm,
        fun _ _ _ => by simp [evalPoly]⟩)
    (fun J (aB, jBv, ()) ml ⟨hjLe, haccEq, aW, hsoaL, hmL, hevI⟩ ih => ?_)
  c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : jBv.toNat < nt := by dsimp [Arg.val] at hjLtB; simpa [BitVec.ult, nt] using hjLtB
    have hcertML : (bytes cP cert ⋆ (array (t := i64) soaPtr aW ⋆ F)) ml := sep_cast hmL (by ac_rfl)
    have hoff : ∀ (d : Val i64), d.toNat ≤ 3 → (((d + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 :
      Nat)).toNat) = 8 * (d.toNat + 3 * jBv.toNat) := by
      intro d hd
      have hmul : ((3 : Val i64) * jBv).toNat = 3 * jBv.toNat := by
        rw [BitVec.toNat_mul, show (3 : Val i64).toNat = 3 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have hadd : (d + (3 : Val i64) * jBv).toNat = d.toNat + 3 * jBv.toNat := by
        rw [BitVec.toNat_add, hmul]; exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_shiftLeft, hadd, Nat.shiftLeft_eq]
      change (d.toNat + 3 * jBv.toNat) * 8 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h1 : (((1 : Val i64) + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * (1 + 3 *
      jBv.toNat) := hoff (1 : Val i64) (by decide)
    have h2 : (((2 : Val i64) + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * (2 + 3 *
      jBv.toNat) := hoff (2 : Val i64) (by decide)
    have h3 : (((3 : Val i64) + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * (3 + 3 *
      jBv.toNat) := hoff (3 : Val i64) (by decide)
    c0call hAux64; refine ⟨cP, cert, pO, _, hpP, hcF, by rw [h1]; omega, hcertML, ?_⟩
    dsimp only; rw [h1, bvp_rd64_cert_bo hbo (by omega)]; c0call hAux64
    refine ⟨cP, cert, pO, _, hpP, hcF, by rw [h2]; omega, hcertML, ?_⟩
    dsimp only; rw [h2, bvp_rd64_cert_bo hbo (by omega)]; c0call hAux64
    refine ⟨cP, cert, pO, _, hpP, hcF, by rw [h3]; omega, hcertML, ?_⟩
    dsimp only; rw [h3, bvp_rd64_cert_bo hbo (by omega)]
    let cW := pWs.getD (1 + 3 * jBv.toNat) 0#64; let m0W := pWs.getD (2 + 3 * jBv.toNat) 0#64
    let m1W := pWs.getD (3 + 3 * jBv.toNat) 0#64
    have haLt : aB.toNat < cB.toNat := by omega
    have hsoaML : (array (t := i64) soaPtr aW ⋆ (bytes cP cert ⋆ F)) ml := sep_cast hmL (by ac_rfl)
    obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30 haLt
    c0s; refine bvp_wp_st64 soaPtr aB.toNat (by omega) hsoaML (by dsimp [Arg.val]; rw [hidx0])
      fun m1 hm1 => ?_
    c0s; refine bvp_wp_st64 soaPtr (cB.toNat + aB.toNat) (by simp [hsoaL]; omega) hm1
      (by dsimp [Arg.val]; rw [hidx1]) fun m2 hm2 => ?_
    c0s; refine bvp_wp_st64 soaPtr (2 * cB.toNat + aB.toNat) (by simp [hsoaL]; omega) hm2
      (by dsimp [Arg.val]; rw [hidx2]) fun m3 hm3 => ?_
    c0fg
    have hacc1 : (aB + 1#64).toNat = aB.toNat + 1 := by exact inc_nat (by omega)
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := by exact inc_nat (by omega)
    have htk : poly.take (jBv.toNat + 1) = poly.take jBv.toNat ++ [⟨cW, m0W, m1W⟩] := by
      rw [List.take_add_one (l := poly) (i := jBv.toNat), hpolyGet jBv.toNat hjLt]; rfl
    let soa' := ((aW.set aB.toNat (0#64 - cW)).set
      (cB.toNat + aB.toNat) m0W).set (2 * cB.toNat + aB.toNat) m1W
    change (array (t := i64) soaPtr soa' ⋆ _) m3 at hm3
    refine ih (aB + 1#64, jBv + 1#64, ()) m3 (by dsimp only; rw [hj1]; omega)
      ⟨by omega, by omega, soa', by simp [soa', hsoaL], sep_cast hm3 (by ac_rfl), fun w hw env =>
        ?_⟩
    rw [hacc1, hj1]; dsimp only [soa']
    rw [ts_wr_snoc aW cB.toNat aB.toNat (0#64 - cW) m0W m1W haLt (by omega), evalPoly_snoc, hevI w
      hw env, htk, List.map_append, List.map_singleton, evalPoly_snoc, BitVec.add_assoc]
  · have hjEq : jBv.toNat = nt := by
      have h : ¬ jBv.toNat < nt := by dsimp [Arg.val] at hjGeB; simpa [BitVec.ult, nt] using hjGeB
      omega
    c0fg; refine hQ aB aW ml hsoaL hmL fun _ => ⟨by omega, by omega, fun w hw env => ?_⟩
    rw [hevI w hw env, show jBv.toNat = poly.length by omega, List.take_length,
      evPoly_neg hw env poly, ← BitVec.sub_eq_add_neg]
private def evProd {w : Nat} (val : Nat → BitVec w) (stk : List Nat) : BitVec w := stk.foldl (fun p
  t => p * val t) 1#w
private theorem evProd_snoc {w : Nat} (val : Nat → BitVec w) (stk : List Nat) (t : Nat) : evProd val
    (stk ++ [t]) = evProd val stk * val t := by simp [evProd, List.foldl_append]
private def evSum {w : Nat} (val : Nat → BitVec w) (stk : List (Nat × BitVec 64)) : BitVec w :=
  stk.foldl (fun s p => s + p.2.truncate w * val p.1) 0#w
private theorem evSum_snoc {w : Nat} (val : Nat → BitVec w) (stk : List (Nat × BitVec 64)) (t : Nat)
    (sc : BitVec 64) : evSum val (stk ++ [(t, sc)]) = evSum val stk + sc.truncate w * val t := by
  simp [evSum, List.foldl_append]
private def pTids (sW : List (BitVec 64)) (sp : Nat) : List Nat := (List.range sp).map fun i =>
  (sW.getD i 0#64).toNat
private theorem pTids_succ (sW : List (BitVec 64)) (n : Nat) : pTids sW (n + 1) = pTids sW n ++
    [(sW.getD n 0#64).toNat] := by simp [pTids, List.range_succ]
private theorem pTids_congr (sW : List (BitVec 64)) (n k : Nat) (v : BitVec 64) (hk : n ≤ k) : pTids
    (sW.set k v) n = pTids sW n := by
  unfold pTids; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  rw [getD_set_ne (by omega)]
private def sPairs (sW : List (BitVec 64)) (sp : Nat) : List (Nat × BitVec 64) := (List.range
  sp).map fun i => ((sW.getD (2 * i) 0#64).toNat, sW.getD (2 * i + 1) 0#64)
private theorem sPairs_succ (sW : List (BitVec 64)) (n : Nat) : sPairs sW (n + 1) = sPairs sW n ++
    [((sW.getD (2 * n) 0#64).toNat, sW.getD (2 * n + 1) 0#64)] := by simp [sPairs, List.range_succ]
private theorem sPairs_congr (sW : List (BitVec 64)) (n k : Nat) (v : BitVec 64) (hk : 2 * n ≤ k) :
    sPairs (sW.set k v) n = sPairs sW n := by
  unfold sPairs; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  rw [getD_set_ne (by omega), getD_set_ne (by omega)]
private theorem bvLit_ev {d : DagView} {w tid : Nat} {val : Nat → BitVec w} {nr : NodeRec} (hHom :
    IsBvHom d w val) (hw : ValidWidth w) (htid : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr)
    (hns : d.nodeSortExt tid = .bv w) (har : nr.ar = .literal) (hop : nr.op = NodeOp.bvLit.toUInt16)
    (hbnd : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode tid).size) : (nr.a1.toNat = 0 → val tid =
    0#w) ∧ (0 < nr.a1.toNat → ∀ h : nr.a0.toNat < (d.litsForNode tid).size, val tid =
    ((d.litsForNode tid)[nr.a0.toNat]'h).toBitVec.truncate w) := by
  rcases litLimbs_le (d.litsForNode tid) nr.a1.toNat nr.a0.toNat hbnd with ⟨limbs, hex, h0, hpos⟩
  have hval := hHom.1 tid htid nr limbs hnr hns har hop hex
  refine ⟨fun hz => by rw [hval, h0 hz]; rfl, fun hp hlt => ?_⟩
  rw [hval]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.truncate, BitVec.toNat_setWidth]
  rw [← Nat.mod_mod_of_dvd (limbsToNat limbs) (validWidth_dvd_pow64 hw), hpos hp hlt]; rfl
private theorem wp_lit64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hLitBase :
    Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec) (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) {wfMode
    : WfMode} {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} (hctx :
    RawDagCtx wfMode iP cP in0 cert p rom c aS aSy aN) {tidBv a0Bv : BitVec 32} (hidx : a0Bv.toNat <
    ((⟨p, c⟩ : DagView).litsForNode tidBv.toNat).size) {addrVal : BitVec 64} {R Rnode : Mem 64 →
    Prop} (hm : (bytes iP in0 ⋆ bytes cP cert ⋆ R) m) (hmN : (bytes addrVal (rawNodeRec in0 cert
    tidBv.toNat).toBytes ⋆ Rnode) m) (ha0Eq : (rawNodeRec in0 cert tidBv.toNat).a0 = a0Bv) {k : Tup
    Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).litsForNode
    tidBv.toNat)[a0Bv.toNat]'hidx).toBitVec, ())) m) : wp Γ Q X (.call (as := [i64, i64, i32]) (bs
    := [i64]) "cpc_node_lit_base" (Arg.var iP, Arg.var cP, Arg.var tidBv, ()) fun lb => .load i32
    (Arg.var addrVal) fun ld => .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun idx64 => .call (as
    := [i64, i64]) (bs := [i64]) "cpc_rd_u64" (Arg.var lb.fst, Arg.var idx64.fst, ()) k) m := by
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hin0Fit := hdag.2.1; have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcF := hdagC.2.1; let raw := rawNodeRec in0 cert tidBv.toNat
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLitBase
  refine ⟨in0, cert, R, hdag, hm, ?_⟩; dsimp only
  refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
  rw [ha0Eq]; c0_hstraight; rw [← hpHdr, ← hcHdr, ← hnP]
  have rdLit : ∀ (bPtr : BitVec 64) (bs : List UInt8) (off : Nat) (F' : Mem 64 → Prop), bPtr.toNat +
    bs.length < 2 ^ 64 → off + 8 * (a0Bv.toNat + 1) ≤ bs.length → u64AtByteOff bs off a0Bv.toNat =
    (((⟨p, c⟩ : DagView).litsForNode tidBv.toNat)[a0Bv.toNat]'hidx).toBitVec → (bytes bPtr bs ⋆ F')
    m → wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_rd_u64"
        (Arg.var (bPtr + BitVec.ofNat 64 off), Arg.var (BitVec.setWidth 64 a0Bv), ()) k) m := by
    intro bPtr bs off F' hfit hbnd hval hmB; c0call hRd64
    refine ⟨bPtr, bs, off, _, rfl, hfit, by rw [bv32_setWidth64_toNat]; omega, hmB, ?_⟩
    dsimp only; rwa [bv32_setWidth64_toNat, hval]
  by_cases hltP : tidBv.toNat < p.nodes.size
  · simp only [hltP, ↓reduceIte]
    have hidxP : a0Bv.toNat < p.lits.size := by simpa [DagView.litsForNode, hltP] using hidx
    rcases prob_lit_eq_u64AtByteOff hsp hidxP with ⟨hbndP, hvalP⟩
    exact rdLit iP in0 p.header.layout.litOff (bytes cP cert ⋆ R) hin0Fit hbndP ((congrArg
      UInt64.toBitVec hvalP).symm.trans (by simp [DagView.litsForNode, hltP])) (sep_cast hm
      (by ac_rfl))
  · simp only [hltP, ↓reduceIte]
    have hidxC : a0Bv.toNat < c.litsX.size := by simpa [DagView.litsForNode, hltP] using hidx
    rcases cert_litX_eq_u64AtByteOff hdc hidxC with ⟨hbndC, hvalC⟩
    exact rdLit cP cert c.header.layout.litXOff (bytes iP in0 ⋆ R) hcF hbndC ((congrArg
      UInt64.toBitVec hvalC).symm.trans (by simp [DagView.litsForNode, hltP])) (sep_cast hm
      (by ac_rfl))
private theorem vshl_lo {vC : BitVec 64} (hv8 : vC.toNat < 8) : ((1 : Val i64) <<< ((vC <<<
    (OfNat.ofNat 3 : Nat)).toNat % 64)) = (1#64 <<< (8 * vC.toNat)) := by
  have he : (vC <<< (OfNat.ofNat 3 : Nat)).toNat % 64 = 8 * vC.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; change (vC.toNat * 8 % 2 ^ 64) % 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [he]; rfl
private theorem vshl_hi {vC : BitVec 64} (hv8 : 8 ≤ vC.toNat) (hv16 : vC.toNat < 16) : ((1 : Val
    i64) <<< (((vC - (8 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat % 64)) = (1#64 <<< (8 *
    (vC.toNat - 8))) := by
  have hsub : (vC - (8 : Val i64)).toNat = vC.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (8 : Val i64).toNat = 8 from rfl]; exact hv8)),
      show (8 : Val i64).toNat = 8 from rfl]
  have he : ((vC - (8 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat % 64 = 8 * (vC.toNat - 8) := by
    rw [BitVec.toNat_shiftLeft, hsub, Nat.shiftLeft_eq]
    change ((vC.toNat - 8) * 8 % 2 ^ 64) % 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [he]; rfl
private theorem mon_push2 {d : DagView} {w sp : Nat} {a0 a1 : UInt32}
    {sW : List (BitVec 64)} (hsp2 : sp + 2 ≤ 32) (hstkL : sW.length = 32)
    (ha0Lt : a0.toNat < d.nNodes) (ha1Lt : a1.toNat < d.nNodes)
    (h0S : d.nodeSortExt a0.toNat = .bv w) (h1S : d.nodeSortExt a1.toNat = .bv w)
    (hsOk : ∀ i < sp, (sW.getD i 0#64).toNat < d.nNodes ∧ d.nodeSortExt (sW.getD i 0#64).toNat = .bv
      w) :
    let stk' := (sW.set sp (BitVec.setWidth 64 a0.toBitVec)).set
      (sp + 1) (BitVec.setWidth 64 a1.toBitVec)
    (∀ i < sp + 2, (stk'.getD i 0#64).toNat < d.nNodes ∧ d.nodeSortExt (stk'.getD i 0#64).toNat =
      .bv w) ∧
    ∀ val : Nat → BitVec w, evProd val (pTids stk' (sp + 2)) = evProd val (pTids sW sp) * (val
      a0.toNat * val a1.toNat) := by
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi1 : i = sp + 1
    · subst hi1; rw [getD_set_eq (by simp [hstkL]; omega), bv32_setWidth64_toNat]
      exact ⟨ha1Lt, h1S⟩
    · rw [getD_set_ne hi1]; by_cases hi0 : i = sp
      · subst hi0; rw [getD_set_eq (by omega), bv32_setWidth64_toNat]; exact ⟨ha0Lt, h0S⟩
      · rw [getD_set_ne hi0]; exact hsOk i (by omega)
  · rw [pTids_succ, pTids_succ, evProd_snoc, evProd_snoc]; dsimp [stk']
    rw [pTids_congr _ sp (sp + 1) _ (by omega), pTids_congr _ sp sp _ (Nat.le_refl _), getD_set_eq
      (by simp [hstkL]; omega), getD_set_ne (by omega), getD_set_eq (by omega),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
    ac_rfl
private theorem pop_sp {spB bB : BitVec 64} (hspB : (0#64).ult spB = true) (hbudB : (0#64).ult bB =
    true) : 0 < spB.toNat ∧ 0 < bB.toNat ∧ (spB - 1#64).toNat = spB.toNat - 1 ∧ (bB - 1#64).toNat <
    bB.toNat := by
  have h1 : 0 < spB.toNat := by simpa [BitVec.ult] using hspB
  have h2 : 0 < bB.toNat := by simpa [BitVec.ult] using hbudB
  exact ⟨h1, h2,
    by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ spB.toNat from h1))]; rfl,
    by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ bB.toNat from h2))]
       change bB.toNat - 1 < _; omega⟩
private theorem mon_unStk {iP cP wP sP oP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {F : Mem 64 → Prop} (sW : List (BitVec 64)) (c' m0' m1' : BitVec 64) (m' : Mem 64)
    (hL : sW.length = 32)
    (hm' : (array (t := i64) sP sW ⋆ (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ F) ⋆
      array (t := i64) oP [c', m0', m1']) m') :
    (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region sP 256 ⋆
      array (t := i64) oP [c', m0', m1'] ⋆ F) m' := by
  have hA : (array64 sP sW ⋆ ((bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ F) ⋆
      array (t := i64) oP [c', m0', m1'])) m' := by
    rw [bvp_arr64_eq]; exact sep_cast hm' (by ac_rfl)
  have hB := sep_mono (fun _ h => array64_to_region_len hL (by decide) h) hA
  change (region sP 256 ⋆ _) m' at hB; exact sep_cast hB (by ac_rfl)
private theorem mon_neg_ok {d : DagView} {w : Nat} (hw : ValidWidth w) {t32 rT : BitVec 32}
    {nr : NodeRec} {sp1 : Nat} {cBv m0Bv m1Bv : BitVec 64} {sW : List (BitVec 64)}
    {vmT : List UInt32} (hstkL : sW.length = 32) (hsp : sp1 < 32) (htLt : t32.toNat < d.nNodes)
    (hnr : d.nodeRec? t32.toNat = some nr) (htS : d.nodeSortExt t32.toNat = .bv w)
    (har1 : nr.ar = .inline1) (hopNeg : nr.op = NodeOp.bvneg.toUInt16)
    (h0N : nr.a0.toNat < t32.toNat) (h0S : d.nodeSortExt nr.a0.toNat = .bv w)
    (hsOk : ∀ i < sp1, (sW.getD i 0#64).toNat < d.nNodes ∧
      d.nodeSortExt (sW.getD i 0#64).toNat = .bv w)
    (hiS : ∀ val : Nat → BitVec w, IsBvHom d w val →
      let env := fun v => val (vmT.getD v 0).toNat
      evalTerm env ⟨cBv, m0Bv, m1Bv⟩ * (evProd val (pTids sW sp1) * val t32.toNat) = val rT.toNat) :
    let stk' := sW.set sp1 (BitVec.setWidth 64 nr.a0.toBitVec)
    (∀ i < sp1 + 1, (stk'.getD i 0#64).toNat < d.nNodes ∧
      d.nodeSortExt (stk'.getD i 0#64).toNat = .bv w) ∧
    ∀ val : Nat → BitVec w, IsBvHom d w val →
      let env := fun v => val (vmT.getD v 0).toNat
      evalTerm env ⟨cBv * 0xFFFFFFFFFFFFFFFF#64, m0Bv, m1Bv⟩ *
        evProd val (pTids stk' (sp1 + 1)) = val rT.toNat := by
  intro stk'; refine ⟨fun i hi => ?_, fun val hHom => ?_⟩
  · dsimp [stk']; by_cases hi0 : i = sp1
    · subst hi0; rw [getD_set_eq (by omega), bv32_setWidth64_toNat]
      exact ⟨Nat.lt_trans h0N htLt, h0S⟩
    · rw [getD_set_ne hi0]; exact hsOk i (by omega)
  · have hev := ((hHom.2 t32.toNat htLt nr hnr htS).1 har1 hopNeg)
    have h0 := hiS val hHom; dsimp only at h0; rw [hev] at h0
    rw [pTids_succ, evProd_snoc]; dsimp [stk']
    rw [pTids_congr _ sp1 sp1 _ (Nat.le_refl _), getD_set_eq (by omega), bv32_setWidth64_toNat]
    unfold evalTerm at h0 ⊢; dsimp only at h0 ⊢
    rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw), ← h0]
    simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]; rfl
public theorem cpc_bv_read_monom_wp (Γ : Env) (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hLitBase
    : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec) (hLitBnd : Γ.Has "cpc_node_lit_bound"
    cpcNodeLitBoundSpec) : ∀ xs m Q X, cpcBvReadMonomSpec xs m Q X → Func.wp Γ
    cpc_bv_read_monom_body xs m Q X := by
  rintro ⟨wP, rT, vmP, nvB, sP, oP, ⟨⟩⟩ m Q X ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS,
    aSy, aN, st, vmO, w, o0, o1, o2, F, hctx, hstEq, hw, hvmP, hvmO, hrLt, hrS, hstkFit, houtFit,
    hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let vmT := auxVmapTids (cert.drop vmO) 0 nvB.toNat
  rcases hvmO with ⟨hnv16, hvmB, _⟩
  obtain ⟨hdag, hcF, htotN32, hnbE, hstIn0, hstCert, hsTN⟩ := acc_ctx hctx hstEq
  let Rmon : Mem 64 → Prop := bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ F
  let Rmon0 : Mem 64 → Prop := Rmon ⋆ array (t := i64) oP [o0, o1, o2]
  have hmReg : (region sP 256 ⋆ Rmon0) m := sep_cast hm (by dsimp only [Rmon0, Rmon]; ac_rfl)
  obtain ⟨stk0, hstk0L, hmCarv⟩ := region_carve_array64_frame (cnt := 32) (by decide) (by omega)
    hmReg
  rw [bvp_arr64_eq, show 256 - 8 * 32 = 0 from rfl, region_zero] at hmCarv
  have hmSt0 : (bytes wP st.toBytes ⋆ (array (t := i64) sP stk0 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
    array (t := i64) oP [o0, o1, o2] ⋆ F)) m := sep_cast hmCarv
    (by dsimp only [Rmon0, Rmon]; ac_rfl)
  unfold Func.wp cpc_bv_read_monom_body; c0s; refine wp_load_state_0 hmSt0 rfl ?_; c0s; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0s; rw [hstCert]
  have hmStk0 : (array (t := i64) sP stk0 ⋆ (bytes wP st.toBytes ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
    array (t := i64) oP [o0, o1, o2] ⋆ F)) m := sep_cast hmCarv
    (by dsimp only [Rmon0, Rmon]; ac_rfl)
  c0s; refine bvp_wp_st64 sP 0 (by omega) hmStk0 (by dsimp [Arg.val]; simp) fun m0 hm0 => ?_
  have hmSt_m0 : (bytes wP st.toBytes ⋆ (array (t := i64) sP (stk0.set 0 (BitVec.setWidth 64 rT)) ⋆
    bytes iP in0 ⋆ bytes cP cert ⋆ array (t := i64) oP [o0, o1, o2] ⋆ F)) m0 := sep_cast hm0
    (by ac_rfl)
  c0s; refine wp_load_state_u32 108 hmSt_m0 (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes
    ?_
  rw [hsTN]; c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i64, i64, i64]) (fun (cBv, m0Bv, m1Bv, spB, bB, ()) ml =>
      spB.toNat ≤ 32 ∧ monomValid m0Bv m1Bv ∧ ∃ sW : List (BitVec 64), sW.length = 32 ∧ (array (t :=
        i64) sP sW ⋆ Rmon0) ml ∧ (∀ i < spB.toNat, (sW.getD i 0#64).toNat < d.nNodes ∧ d.nodeSortExt
        (sW.getD i 0#64).toNat = .bv w) ∧
        ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
          evalTerm env ⟨cBv, m0Bv, m1Bv⟩ * evProd val (pTids sW spB.toNat) = val rT.toNat)
    (fun (_, _, _, _, bB, ()) _ => bB.toNat)
    (fun J hJ => by
      c0fg
      refine hJ (1#64, 0#64, 0#64, 1#64, _, ()) m0 ⟨by decide, ⟨by decide, by decide⟩,
        stk0.set 0 (BitVec.setWidth 64 rT), by simp [hstk0L], sep_cast hm0
          (by dsimp only [Rmon0, Rmon]; ac_rfl),
        fun i hi => ?_, fun val _ => ?_⟩
      · obtain rfl : i = 0 := by change i < 1 at hi; omega
        rw [getD_set_eq (by omega), bv32_setWidth64_toNat]; exact ⟨hrLt, hrS⟩
      · dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, pTids, List.range_one,
          List.map_singleton, getD_set_eq (by omega), bv32_setWidth64_toNat]
        unfold evalTerm evProd
        rw [truncate_one (validWidth_pos hw), evalMonom_zero, BitVec.mul_one, List.foldl_cons,
          List.foldl_nil, BitVec.one_mul, BitVec.one_mul])
    (fun J (cBv, m0Bv, m1Bv, spB, bB, ()) ml ⟨hspLe, hval, sW, hstkL, hmL, hsOk, hinv⟩ ih => ?_)
  have hr0L : Q (0#64, ()) ml := hQ 0#64 o0 o1 o2 ml (Or.inl rfl) (mon_unStk sW o0 o1 o2 ml hstkL
    (sep_cast hmL (by dsimp only [Rmon0, Rmon]; ac_rfl))) (fun h => absurd h (by decide))
  c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
    (fun _ _ m' hm' => by
      subst m'; try dsimp only [Blocks.get]; c0_hstraight; wjz0 hr0L (fun hsp0B => ?_)
      have hsp0 : spB.toNat = 0 := by
        have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hsp0B; exact hsp0B); rw [h]; rfl
      have hmOut : (array (t := i64) oP [o0, o1, o2] ⋆ (array (t := i64) sP sW ⋆ Rmon)) ml :=
        sep_cast hmL (by dsimp only [Rmon0]; ac_rfl)
      c0s; refine bvp_wp_st64 oP 0 (by simp) hmOut (by dsimp [Arg.val]; simp) fun m1 hm1 => ?_
      c0s; refine bvp_wp_st64 oP 1 (by simp) hm1 (by dsimp [Arg.val]; rfl) fun m2 hm2 => ?_
      c0s; refine bvp_wp_st64 oP 2 (by simp) hm2 (by dsimp [Arg.val]; rfl) fun m3 hm3 => ?_
      c0fg; refine hQ 1#64 cBv m0Bv m1Bv m3 (Or.inr rfl) (mon_unStk sW cBv m0Bv m1Bv m3 hstkL
        (sep_cast hm3 (by dsimp only [Rmon]; ac_rfl))) fun _ => ⟨hval, fun val hHom => ?_⟩
      have h1 := hinv val hHom; rw [hsp0] at h1; simpa [pTids, evProd] using h1)
    (fun Jexit hJexit => ?_)
  refine wp_jnz_split' (fun hspPosB => ?_) (fun _ => by c0fg; exact hJexit () ml rfl)
  c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0fg; exact hJexit () ml rfl)
  let sp1 := spB - 1#64; obtain ⟨hspPos, hbudPos, hsp1Nat, hbud1⟩ := pop_sp
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hspPosB; exact hspPosB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbudPosB; exact hbudPosB)
  change sp1.toNat = spB.toNat - 1 at hsp1Nat
  have hsp1Mul8 : sp1 * 8#64 = BitVec.ofNat 64 (8 * sp1.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_mul8_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
  have hmStkL : (array (t := i64) sP sW ⋆ Rmon0) ml := hmL
  c0s; refine wp_ld64 sP sp1.toNat (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1Mul8) ?_
  have hgetEq : sW[sp1.toNat]'(by omega) = sW.getD sp1.toNat 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hgetEq]; let t64 := sW.getD sp1.toNat 0#64; let t32 := BitVec.setWidth 32 t64
  have ⟨htid64Lt, htid64Sort⟩ := hsOk sp1.toNat (by omega)
  have htid32Nat : t32.toNat = t64.toNat := by
    dsimp [t32]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans htid64Lt htotN32)]
  have htLt : t32.toNat < d.nNodes := by rwa [htid32Nat]
  have htS : d.nodeSortExt t32.toNat = .bv w := by rwa [htid32Nat]
  have hiS : ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
      evalTerm env ⟨cBv, m0Bv, m1Bv⟩ * (evProd val (pTids sW sp1.toNat) * val t32.toNat) =
        val rT.toNat := fun val hHom => by
    have h := hinv val hHom
    rwa [show spB.toNat = sp1.toNat + 1 by omega, pTids_succ, evProd_snoc, ← htid32Nat] at h
  have hmCL : (bytes cP cert ⋆ (array (t := i64) sP sW ⋆ bytes iP in0 ⋆ bytes wP st.toBytes ⋆ array
    (t := i64) oP [o0, o1, o2] ⋆ F)) ml := sep_cast hmL (by dsimp only [Rmon0, Rmon]; ac_rfl)
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i32, i64]) (fun (m0C, m1C, matC, vC, ()) mlV =>
      mlV = ml ∧ vC.toNat ≤ nvB.toNat ∧ monomValid m0C m1C ∧
      ((matC = 0#32 ∧ m0C = m0Bv ∧ m1C = m1Bv) ∨ (matC = 1#32 ∧ vC.toNat = nvB.toNat ∧
        ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
          evalTerm env ⟨cBv, m0C, m1C⟩ * evProd val (pTids sW sp1.toNat) = val rT.toNat)))
    (fun (_, _, _, vC, ()) _ => nvB.toNat - vC.toNat)
    (fun Jv hJv => by
      c0fg
      exact hJv (m0Bv, m1Bv, 0#32, 0#64, ()) ml ⟨rfl, Nat.zero_le _, hval, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    (fun Jv (m0C, m1C, matC, vC, ()) mlV ⟨hmlV, hvLe, hvalC, hmatSt⟩ ihV => ?_)
  subst mlV; c0_hstraight; refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => ?_)
  · have hvLt : vC.toNat < nvB.toNat := by dsimp [Arg.val] at hvLtB; simpa [BitVec.ult] using hvLtB
    have hvo := bvp_vm_off4 (vC := vC) (by omega)
    c0_hstep_nobound; c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
    refine ⟨cP, cert, vmO, _, hvmP, hcF, by rw [hvo]; omega, hmCL, ?_⟩; dsimp only; c0_hstraight
    refine wp_jnz_split' (fun hmatchB => ?_) (fun _ => by
      c0f; have hv1 : (vC + 1#64).toNat = vC.toNat + 1 := inc_nat (by omega)
      rcases hmatSt with ⟨h0, hm0E, hm1E⟩ | ⟨_, hvEq, _⟩
      · exact ihV (m0C, m1C, matC, vC + 1#64, ()) ml (by dsimp only; rw [hv1]; omega)
          ⟨rfl, by omega, hvalC, Or.inl ⟨h0, hm0E, hm1E⟩⟩
      · omega)
    have hmatchNat : (auxRd32 (cert.drop vmO) (4 * (1 + vC.toNat))).toNat = t32.toNat := by
      have hn := congrArg BitVec.toNat
        (beq_iff_eq.mp (by dsimp [Arg.val] at hmatchB; exact hmatchB))
      change (auxRd32 cert (vmO + (((1 : Val i64) + vC) <<< (OfNat.ofNat 2 : Nat)).toNat)).toNat =
        _ at hn
      rwa [hvo, ← auxRd32_drop, bv32_setWidth64_toNat] at hn
    c0_hstraight
    refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) (fun p m' => m' = ml ∧
      p.1 = (if vC.toNat < 8 then m0C + (1#64 <<< (8 * vC.toNat)) else m0C) ∧ p.2 = (if vC.toNat < 8
      then m1C else m1C + (1#64 <<< (8 * (vC.toNat - 8)))))
      (fun _ (m0N, m1N) m' ⟨hm', hm0N, hm1N⟩ => by
        subst m'; try dsimp only [Blocks.get]; c0_hstraight; wjz0f hr0L (fun hmaskB => ?_)
        have hvalN : monomValid m0N m1N := monomValid_of_or_and_eq_zero (bne_eq_false_iff_eq.mp
          (by dsimp [Arg.val] at hmaskB; exact hmaskB))
        c0f; rcases hmatSt with ⟨_, hm0E, hm1E⟩ | ⟨_, hvEq, _⟩
        · refine ihV (m0N, m1N, 1#32, nvB, ()) ml (by dsimp only; omega) ⟨rfl, Nat.le_refl _, hvalN,
            Or.inr ⟨rfl, rfl, fun val hHom => ?_⟩⟩
          have hvEnv : val ((vmT.getD vC.toNat 0).toNat) = val t32.toNat := by
            rw [vmT_getD hvLt, hmatchNat]
          rw [← hiS val hHom]; unfold evalTerm
          dsimp only at hm0N hm1N ⊢; rw [hm0N, hm1N, hm0E, hm1E]; by_cases h8 : vC.toNat < 8
          · simp only [h8, ↓reduceIte]; rw [evMon_lo h8 hval _, hvEnv]; ac_rfl
          · simp only [h8, ↓reduceIte]; rw [evMon_hi (by omega) (by omega) hval _, hvEnv]; ac_rfl
        · omega)
      (fun Jlane hJlane => ?_)
    refine wp_jnz_split' (fun hv8B => ?_) (fun hvGe8B => ?_)
    · c0fg
      have hv8 : vC.toNat < 8 := by
        dsimp [Arg.val] at hv8B; simpa [liftCmp, CmpOp.evalBool, CmpOp.evalBits, BitVec.ult] using
          hv8B
      rw [vshl_lo hv8]; exact hJlane (_, _) ml ⟨rfl, by simp [hv8], by simp [hv8]⟩
    · c0fg
      have hvGe8 : 8 ≤ vC.toNat := by
        have h : ¬ vC.toNat < 8 := by
          dsimp [Arg.val] at hvGe8B
          simpa [liftCmp, CmpOp.evalBool, CmpOp.evalBits, BitVec.ult] using hvGe8B
        omega
      have hnot8 : ¬ vC.toNat < 8 := by omega
      rw [vshl_hi hvGe8 (by omega)]; exact hJlane (_, _) ml ⟨rfl, by simp [hnot8], by simp [hnot8]⟩
  · c0_hstep_nobound; c0_hstraight
    refine wp_jnz_split' (fun hmat0B => ?_) (fun hmatNeB => by
      c0f
      have hmatNe : matC ≠ 0#32 := beq_eq_false_iff_ne.mp
        (by dsimp [Arg.val] at hmatNeB; exact hmatNeB)
      rcases hmatSt with ⟨h0, _, _⟩ | ⟨_, _, hdone⟩
      · exact absurd h0 hmatNe
      · exact ih (cBv, m0C, m1C, sp1, bB - 1#64, ()) ml hbud1
          ⟨by omega, hvalC, sW, hstkL, hmL, fun i hi => hsOk i (by omega), hdone⟩)
    have hmat0 : matC = 0#32 := beq_iff_eq.mp (by dsimp [Arg.val] at hmat0B; exact hmat0B)
    rcases hmatSt with ⟨_, hm0E, hm1E⟩ | ⟨h1, _, _⟩
    · cases hm0E.symm; cases hm1E.symm
      obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt htLt
      have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
      rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, hLitB, _, _⟩
      have hchSorts := bvp_ch_sorts hctx htLt hnr
      have hmBL : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sP sW ⋆ bytes wP st.toBytes ⋆
        array (t := i64) oP [o0, o1, o2] ⋆ F)) ml := sep_cast hmL
        (by dsimp [cpcBufs, Rmon0, Rmon]; ac_rfl)
      have hmDagL : (bytes iP in0 ⋆ bytes cP cert ⋆ _) ml := hmBL; c0call hAddr
      refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact htLt, hmBL, ?_⟩
      obtain ⟨Rnode, hmN⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) hmBL
      let raw := rawNodeRec in0 cert t32.toNat
      change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ Rnode) ml at hmN
      dsimp only; c0s
      refine wp_load_bytes_off 8 rfl (by decide) hmN (congrArg (_ + ·) rfl) rlen rlen
        raw.slice_op_ar ?_
      c0s; refine wp_load_bytes_off 8 rfl (by decide) hmN (congrArg (_ + ·) rfl) rlen rlen
        raw.slice_op_ar ?_
      c0_hstraight; c0_hstep_nobound
      refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_) (fun
        JnotLit hJnotLit => ?_)
      · subst m'; try dsimp only [Blocks.get]; c0_hstep_nobound; c0s
        refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_) (fun
          JnotNeg hJnotNeg => ?_)
        · subst m'; try dsimp only [Blocks.get]; c0_hstraight
          refine wp_jnz_split' (fun har2B => ?_) (fun _ => by c0fg; exact hr0L)
          c0_hstraight; refine wp_jnz_split' (fun hopMulB => ?_) (fun _ => by c0fg; exact hr0L)
          obtain ⟨har2, hopMul⟩ := bvp_dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq hopEq
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopMulB; exact hopMulB)
          rcases hchSorts.2 w htS har2 (Or.inr (Or.inr hopMul)) with ⟨h0N, h1N, h0S, h1S⟩
          c0_hstraight; wjz0 hr0L (fun hsp2B => ?_)
          have hsp2Le : sp1.toNat + 2 ≤ 32 := by
            have h : ¬ 32 < (sp1 + 2#64).toNat := by
              dsimp [Arg.val] at hsp2B; simpa [BitVec.ult, sp1] using hsp2B
            rw [bv64_add_toNat (by rw [show (2#64).toNat = 2 from rfl]; omega), show (2#64).toNat =
              2 from rfl] at h; omega
          c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
          rw [ha0Eq]; c0s; refine bvp_wp_st64 sP sp1.toNat (by omega) hmStkL
            (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1Mul8) fun m1 hm1 => ?_
          have hmBufs1 : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sP (sW.set sp1.toNat
            (BitVec.setWidth 64 nr.a0.toBitVec)) ⋆ bytes wP st.toBytes ⋆ array (t := i64) oP [o0,
            o1, o2] ⋆ F)) m1 := sep_cast hm1
            (by unfold cpcBufs; simp only [↓reduceIte]; dsimp [Arg.val, Rmon0, Rmon]; ac_rfl)
          have hmNode1 := (focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) hmBufs1).choose_spec
          change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ _) m1 at hmNode1
          c0s; refine wp_load_bytes_off 4 rfl (by decide) hmNode1 rfl rlen rlen raw.slice_a1 ?_
          rw [ha1Eq]
          have hsp1_1Mul8 : (sp1 + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (sp1.toNat + 1)) := by
            have ha : (sp1 + 1#64).toNat = sp1.toNat + 1 := bv64_add_toNat
              (by rw [show (1#64).toNat = 1 from rfl]; omega)
            apply BitVec.eq_of_toNat_eq; rw [bv64_mul8_toNat_of_lt (by rw [ha]; omega), ha,
              bv64_ofNat_toNat_of_lt (by omega)]
          c0s; refine bvp_wp_st64 sP (sp1.toNat + 1) (by simp [hstkL]; omega) hm1
            (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1_1Mul8) fun m2 hm2 => ?_
          c0f
          have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 := bv64_add_toNat
            (by rw [show (2#64).toNat = 2 from rfl]; omega)
          let stk' := (sW.set sp1.toNat (BitVec.setWidth 64 nr.a0.toBitVec)).set (sp1.toNat + 1)
            (BitVec.setWidth 64 nr.a1.toBitVec)
          obtain ⟨hokN, hevStk⟩ := mon_push2 (d := d) hsp2Le hstkL (Nat.lt_trans h0N htLt)
            (Nat.lt_trans h1N htLt) h0S h1S (fun i hi => hsOk i (by omega))
          refine ih (cBv, m0Bv, m1Bv, sp1 + 2#64, bB - 1#64, ()) m2 hbud1 ⟨hsp2Nat ▸ hsp2Le,
            hvalC, stk', by simp [stk', hstkL], sep_cast hm2 (by dsimp only [Rmon0, Rmon]; ac_rfl),
            hsp2Nat ▸ hokN, fun val hHom => ?_⟩
          have hev := ((hHom.2 t32.toNat htLt nr hnr htS).2.2.2.1 har2 hopMul)
          have h0 := hiS val hHom; rw [hev] at h0; rw [hsp2Nat]; dsimp only [stk'] at hevStk ⊢
          rw [hevStk val, ← h0]
        · refine wp_jnz_split' (fun har1B => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
          c0_hstraight
          refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
          obtain ⟨har1, hopNeg⟩ := bvp_dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq hopEq
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B; exact har1B)
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB; exact hopNegB)
          rcases hchSorts.1 w htS har1 hopNeg with ⟨h0N, h0S⟩; c0_hstraight; wjz0 hr0L fun hb => ?_
          have hspLt32 : sp1.toNat < 32 := by
            have h : ¬ 32 ≤ sp1.toNat := by dsimp [Arg.val] at hb; simpa [BitVec.ule, sp1] using hb
            omega
          c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
          rw [ha0Eq]; c0s; refine bvp_wp_st64 sP sp1.toNat (by omega) hmStkL
            (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1Mul8) fun m1 hm1 => ?_
          c0f; have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := inc_nat (by omega)
          let stk' := sW.set sp1.toNat (BitVec.setWidth 64 nr.a0.toBitVec)
          obtain ⟨hokN, hevOk⟩ := mon_neg_ok hw hstkL (by omega) htLt hnr htS har1 hopNeg h0N h0S
            (fun i hi => hsOk i (by omega)) hiS
          refine ih (cBv * 0xFFFFFFFFFFFFFFFF#64, m0Bv, m1Bv, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
            ⟨by rw [hsp1_1]; omega, hvalC, stk', by simp [stk', hstkL], sep_cast hm1
              (by dsimp only [Rmon0, Rmon]; ac_rfl), by rw [hsp1_1]; exact hokN,
              by rw [hsp1_1]; exact hevOk⟩
      · refine wp_jnz_split' (fun har4B => ?_) (fun _ => by c0fg; exact hJnotLit () ml rfl)
        c0_hstraight
        refine wp_jnz_split' (fun hopLitB => ?_) (fun _ => by c0fg; exact hJnotLit () ml rfl)
        obtain ⟨har4, hopLit⟩ := bvp_dec_ar_op .literal NodeOp.bvLit.toUInt16 harEq hopEq
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har4B; exact har4B)
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopLitB; exact hopLitB)
        have hlB : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode t32.toNat).size := hLitB har4
        c0call hLitBnd; refine ⟨in0, cert, _, hdag, hmDagL, ?_⟩; dsimp only; c0_hstep_nobound
        c0s; refine wp_load_bytes_off 4 rfl (by decide) hmN rfl rlen rlen raw.slice_a1 ?_
        rw [ha1Eq]; c0_hstraight; refine wp_jnz_split'
          (fun ha1_0B => by
            c0f; have ha1_0 : nr.a1.toNat = 0 := by
              have h := beq_iff_eq.mp (by dsimp [Arg.val] at ha1_0B; exact ha1_0B)
              change nr.a1.toBitVec.toNat = 0; rw [h]; rfl
            refine ih (0#64, m0Bv, m1Bv, sp1, bB - 1#64, ()) ml hbud1 ⟨by omega, hvalC, sW, hstkL,
              hmL, fun i hi => hsOk i (by omega), fun val hHom => ?_⟩
            have hl0 := (bvLit_ev hHom hw htLt hnr htS har4 hopLit hlB).1 ha1_0
            have h0 := hiS val hHom; dsimp only at h0
            rw [hl0, BitVec.mul_zero, BitVec.mul_zero] at h0
            dsimp only; unfold evalTerm; simp [← h0])
          (fun ha1_ne0B => by
            have ha1Pos : 0 < nr.a1.toNat := Nat.pos_of_ne_zero fun hz =>
              beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at ha1_ne0B; exact ha1_ne0B)
                (BitVec.eq_of_toNat_eq (show nr.a1.toBitVec.toNat = (0#32).toNat from hz))
            c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
            rw [ha0Eq]; c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0f; exact
              hr0L)
            have ha0LtLits : nr.a0.toNat < (d.litsForNode t32.toNat).size := by omega
            c0s; refine wp_lit64 hLitBase hRd64 hctx ha0LtLits hmDagL hmN ha0Eq ?_; c0f
            let w0Bv := ((d.litsForNode t32.toNat)[nr.a0.toNat]'ha0LtLits).toBitVec
            refine ih (cBv * w0Bv, m0Bv, m1Bv, sp1, bB - 1#64, ()) ml hbud1 ⟨by omega, hvalC, sW,
              hstkL, hmL, fun i hi => hsOk i (by omega), fun val hHom => ?_⟩
            have hlv := (bvLit_ev hHom hw htLt hnr htS har4 hopLit hlB).2 ha1Pos ha0LtLits
            have h0 := hiS val hHom; rw [hlv] at h0; unfold evalTerm at h0 ⊢; dsimp only at h0 ⊢
            rw [truncate_mul (validWidth_le64 hw), ← h0]; ac_rfl)
    · rw [hmat0] at h1; cases h1
private theorem nNodes_lt_noneId {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c : Cert}
    (hdag : RawDagFramed true iP in0 cP cert) (hnbE : rawNodeBound true in0 cert =
    (⟨p, c⟩ : DagView).nNodes) : (⟨p, c⟩ : DagView).nNodes < noneId.toNat := by
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, _, _, _, hbnd⟩; rw [← hnbE]; unfold rawNodeBound; exact hbnd
private def packTids (t1 t2 : BitVec 32) : BitVec 64 :=
  BitVec.setWidth 64 t1 ||| (BitVec.setWidth 64 t2 <<< (32 : Nat))
private theorem getLsbD_ge32 (x : BitVec 32) {i : Nat} (hi : 32 ≤ i) : x.getLsbD i = false := by
  have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hpow)
private theorem packTids_lo32 (t1 t2 : BitVec 32) :
    (packTids t1 t2 &&& 0xFFFFFFFF#64) = BitVec.setWidth 64 t1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packTids, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  have hff : (0xFFFFFFFF#64).getLsbD i = decide (i < 32) := by
    have : (0xFFFFFFFF#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := by decide
    rw [this, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    rcases Nat.lt_or_ge i 32 with h32 | h32 <;> simp [hi, h32]
  rw [hff]; rcases Nat.lt_or_ge i 32 with h32 | h32
  · simp [h32]
  · simp [h32]
private theorem packTids_hi32 (t1 t2 : BitVec 32) :
    (packTids t1 t2 >>> (32 : Nat)) = BitVec.setWidth 64 t2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [packTids, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  have h1 : (decide (32 + i < 64) && t1.getLsbD (32 + i)) = false := by
    rw [getLsbD_ge32 t1 (by omega), Bool.and_false]
  rw [h1, Bool.false_or]
  rcases Nat.lt_or_ge i 32 with h32 | h32
  · have h64 : 32 + i < 64 := by omega
    have h32' : ¬ (32 + i < 32) := by omega
    simp [h32, h64, h32', hi, show 32 + i - 32 = i by omega]
  · have h64 : ¬ (32 + i < 64) := by omega
    simp [h64, getLsbD_ge32 t2 h32]
private theorem packTids_setW_lo32 (t1 t2 : BitVec 32) :
    BitVec.setWidth 32 (packTids t1 t2 &&& 0xFFFFFFFF#64) = t1 := by
  rw [packTids_lo32]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans t1.isLt (by decide)), Nat.mod_eq_of_lt t1.isLt]
private theorem packTids_setW_hi32 (t1 t2 : BitVec 32) :
    BitVec.setWidth 32 (packTids t1 t2 >>> (32 : Nat)) = t2 := by
  rw [packTids_hi32]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans t2.isLt (by decide)), Nat.mod_eq_of_lt t2.isLt]
private theorem pk_lo_lt (pk : BitVec 64) : (pk &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
private theorem pk_hi_lt (pk : BitVec 64) : (pk >>> (32 : Nat)).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (show pk.toNat < 2 ^ 32 * 2 ^ 32 from pk.isLt)
private theorem pk_lo_toNat (pk : BitVec 64) :
    (BitVec.setWidth 32 (pk &&& 0xFFFFFFFF#64)).toNat = (pk &&& 0xFFFFFFFF#64).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (pk_lo_lt pk)]
private theorem pk_hi_toNat (pk : BitVec 64) :
    (BitVec.setWidth 32 (pk >>> (32 : Nat))).toNat = (pk >>> (32 : Nat)).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (pk_hi_lt pk)]
private theorem pk_hi_shl32 (pk : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (pk >>> (32 : Nat))) <<< (32 : Nat) =
      (pk >>> (32 : Nat)) <<< (32 : Nat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, pk_hi_toNat, Nat.mod_eq_of_lt (Nat.lt_trans (pk_hi_lt pk) (by decide))]
private def accFac {w : Nat} (val : Nat → BitVec w) (t2 : Nat) : BitVec w :=
  if t2 = noneId.toNat then 1#w else val t2
private theorem accFac_none {w : Nat} (val : Nat → BitVec w) : accFac val noneId.toNat = 1#w := by
  simp [accFac]
private theorem accFac_ne {w : Nat} (val : Nat → BitVec w) {t2 : Nat} (hne : t2 ≠ noneId.toNat) :
    accFac val t2 = val t2 := by simp [accFac, hne]
private def evAccSum {w : Nat} (val : Nat → BitVec w) (stk : List (Nat × Nat × BitVec 64)) :
    BitVec w :=
  stk.foldl (fun s e => s + e.2.2.truncate w * val e.1 * accFac val e.2.1) 0#w
private theorem evAccSum_snoc {w : Nat} (val : Nat → BitVec w) (stk : List (Nat × Nat × BitVec 64))
    (t1 t2 : Nat) (sc : BitVec 64) :
    evAccSum val (stk ++ [(t1, t2, sc)]) =
      evAccSum val stk + sc.truncate w * val t1 * accFac val t2 := by
  simp [evAccSum, List.foldl_append]
private def sTriples (sW : List (BitVec 64)) (sp : Nat) : List (Nat × Nat × BitVec 64) :=
  (List.range sp).map fun i =>
    let pk := sW.getD (2 * i) 0#64
    ((pk &&& 0xFFFFFFFF#64).toNat, (pk >>> (32 : Nat)).toNat, sW.getD (2 * i + 1) 0#64)
private theorem sTriples_succ (sW : List (BitVec 64)) (n : Nat) :
    sTriples sW (n + 1) = sTriples sW n ++
      [((sW.getD (2 * n) 0#64 &&& 0xFFFFFFFF#64).toNat,
        (sW.getD (2 * n) 0#64 >>> (32 : Nat)).toNat, sW.getD (2 * n + 1) 0#64)] := by
  simp [sTriples, List.range_succ]
private theorem sTriples_congr (sW : List (BitVec 64)) (n k : Nat) (v : BitVec 64)
    (hk : 2 * n ≤ k) : sTriples (sW.set k v) n = sTriples sW n := by
  unfold sTriples; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  rw [getD_set_ne (by omega), getD_set_ne (by omega)]
private def AccEntryOk (d : DagView) (w : Nat) (pk : BitVec 64) : Prop :=
  let t1 := (pk &&& 0xFFFFFFFF#64).toNat
  let t2 := (pk >>> (32 : Nat)).toNat
  t1 < d.nNodes ∧ d.nodeSortExt t1 = .bv w ∧
    (t2 = noneId.toNat ∨ (t2 < d.nNodes ∧ d.nodeSortExt t2 = .bv w))
private theorem accEntryOk_pack {d : DagView} {w : Nat} {t1 t2 : BitVec 32}
    (h1 : t1.toNat < d.nNodes ∧ d.nodeSortExt t1.toNat = .bv w)
    (h2 : t2.toNat = noneId.toNat ∨ (t2.toNat < d.nNodes ∧ d.nodeSortExt t2.toNat = .bv w)) :
    AccEntryOk d w (packTids t1 t2) := by
  unfold AccEntryOk
  rw [packTids_lo32, packTids_hi32, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans t1.isLt (by decide)),
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans t2.isLt (by decide))]
  exact ⟨h1.1, h1.2, h2⟩
private theorem acc_uncarve {sp0 : BitVec 64} {sW : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem
    64} (hlen : sW.length = 64) (hm : (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256 ⋆ R) m) :
    (region sp0 768 ⋆ R) m := by
  have ha : (array64 sp0 sW ⋆ (region (sp0 + 512#64) 256 ⋆ R)) m := by
    rw [bvp_arr64_eq]; exact sep_cast hm (by ac_rfl)
  have hb := sep_mono (fun _ h => array64_to_region_len hlen (by decide) h) ha
  change (region sp0 512 ⋆ _) m at hb
  have hc : ((region sp0 512 ⋆ region (sp0 + 512#64) 256) ⋆ R) m := sep_cast hb (by ac_rfl)
  rwa [region_merge_of_sum rfl (show 512 + 256 = 768 from rfl) (by decide)] at hc
private theorem acc_uncarve2 {sp0 : BitVec 64} {u0 u1 u2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array (t := i64) (sp0 + 800#64) [u0, u1, u2] ⋆
      region (sp0 + 824#64) 200 ⋆ R) m) : (region (sp0 + 800#64) 224 ⋆ R) m := by
  have ha : (array64 (sp0 + 800#64) [u0, u1, u2] ⋆ (region (sp0 + 824#64) 200 ⋆ R)) m := by
    rw [bvp_arr64_eq]; exact sep_cast hm (by ac_rfl)
  have hb := sep_mono (fun _ h => array64_to_region_len (n := 3) rfl (by decide) h) ha
  change (region (sp0 + 800#64) 24 ⋆ (region (sp0 + 824#64) 200 ⋆ R)) m at hb
  have hsum : (sp0 + 800#64) + 24#64 = sp0 + 824#64 := by rw [BitVec.add_assoc]; rfl
  have hc : ((region (sp0 + 800#64) 24 ⋆ region ((sp0 + 800#64) + 24#64) 200) ⋆ R) m := by
    rw [hsum]; exact sep_cast hb (by ac_rfl)
  rwa [region_merge_of_sum rfl (show 24 + 200 = 224 from rfl) (by decide)] at hc
private theorem tmp4_eq (p t0 t1 t2 t3 : BitVec 64) : array (t := i64) p [t0, t1, t2, t3] = (array
    (t := i64) p [t0, t1, t2] ⋆ array (t := i64) (p + 24#64) [t3]) := by
  have hsp := array_append (t := i64) p [t0, t1, t2] [t3]
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hsp
  have h24 : BitVec.ofNat 64 (i64.bytes * (0 + 1 + 1 + 1)) = 24#64 := by decide
  rwa [h24] at hsp
private theorem acc_shl1 {sp1 : BitVec 64} (hsp : sp1.toNat < 32) : (sp1 <<< (OfNat.ofNat 1 : Nat))
    * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 * sp1.toNat)) ∧ ((sp1 <<< (OfNat.ofNat 1 : Nat)) + (1
    : Val i64)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 * sp1.toNat + 1)) ∧ ((sp1 + (1 : Val i64))
    <<< (OfNat.ofNat 1 : Nat)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 * sp1.toNat + 2)) ∧ (((sp1
    + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)) * (8 : Val i64) = BitVec.ofNat 64
    (8 * (2 * sp1.toNat + 3)) := by
  have hs0 : (sp1 <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * sp1.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change sp1.toNat * 2 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ha1 : (sp1 + (1 : Val i64)).toNat = sp1.toNat + 1 := bv64_add_toNat
    (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
  have hs1 : ((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * sp1.toNat + 2 := by
    rw [BitVec.toNat_shiftLeft, ha1, Nat.shiftLeft_eq]
    change (sp1.toNat + 1) * 2 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hb0 : ((sp1 <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)).toNat = 2 * sp1.toNat + 1 := by
    rw [bv64_add_toNat (by rw [hs0, show (1 : Val i64).toNat = 1 from rfl]; omega), hs0]; rfl
  have hb1 : (((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)).toNat = 2 *
    sp1.toNat + 3 := by
    rw [bv64_add_toNat (by rw [hs1, show (1 : Val i64).toNat = 1 from rfl]; omega), hs1]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_mul, hs0, show (8 : Val i64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  · rw [BitVec.toNat_mul, hb0, show (8 : Val i64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  · rw [BitVec.toNat_mul, hs1, show (8 : Val i64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  · rw [BitVec.toNat_mul, hb1, show (8 : Val i64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
private theorem acc_push1 {d : DagView} {w sp : Nat} {t1 t2 : BitVec 32} {sc1 : BitVec 64}
    {sW : List (BitVec 64)} (hsp : sp < 32) (hstkL : sW.length = 64)
    (ht1 : t1.toNat < d.nNodes ∧ d.nodeSortExt t1.toNat = .bv w)
    (ht2 : t2.toNat = noneId.toNat ∨ (t2.toNat < d.nNodes ∧ d.nodeSortExt t2.toNat = .bv w))
    (hsOk : ∀ i < sp, AccEntryOk d w (sW.getD (2 * i) 0#64)) :
    let stk' := (sW.set (2 * sp) (packTids t1 t2)).set (2 * sp + 1) sc1
    (∀ i < sp + 1, AccEntryOk d w (stk'.getD (2 * i) 0#64)) ∧
    ∀ val : Nat → BitVec w, evAccSum val (sTriples stk' (sp + 1)) = evAccSum val (sTriples sW sp) +
      sc1.truncate w * val t1.toNat * accFac val t2.toNat := by
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi0 : i = sp
    · subst hi0; rw [getD_set_ne (by omega), getD_set_eq (by omega)]
      exact accEntryOk_pack ht1 ht2
    · rw [getD_set_ne (by omega), getD_set_ne (by omega)]; exact hsOk i (by omega)
  · rw [sTriples_succ, evAccSum_snoc]; dsimp [stk']
    rw [sTriples_congr _ sp (2 * sp + 1) _ (by omega), sTriples_congr _ sp (2 * sp) _ (by omega),
      getD_set_eq (by simp [hstkL]; omega), getD_set_ne (by omega), getD_set_eq (by omega)]
    rw [show (4294967295 : Nat) = (0xFFFFFFFF#64).toNat from rfl, ← BitVec.toNat_and,
      packTids_lo32, packTids_hi32, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans t1.isLt (by decide)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans t2.isLt (by decide))]
private theorem acc_push2 {d : DagView} {w sp : Nat} {l0 r0 l1 r1 : BitVec 32}
    {sc0 sc1 : BitVec 64} {sW : List (BitVec 64)} (hsp2 : sp + 2 ≤ 32)
    (hstkL : sW.length = 64)
    (hl0 : l0.toNat < d.nNodes ∧ d.nodeSortExt l0.toNat = .bv w)
    (hr0 : r0.toNat = noneId.toNat ∨ (r0.toNat < d.nNodes ∧ d.nodeSortExt r0.toNat = .bv w))
    (hl1 : l1.toNat < d.nNodes ∧ d.nodeSortExt l1.toNat = .bv w)
    (hr1 : r1.toNat = noneId.toNat ∨ (r1.toNat < d.nNodes ∧ d.nodeSortExt r1.toNat = .bv w))
    (hsOk : ∀ i < sp, AccEntryOk d w (sW.getD (2 * i) 0#64)) :
    let stk' := (((sW.set (2 * sp) (packTids l0 r0)).set (2 * sp + 1) sc0).set
      (2 * sp + 2) (packTids l1 r1)).set (2 * sp + 3) sc1
    (∀ i < sp + 2, AccEntryOk d w (stk'.getD (2 * i) 0#64)) ∧
    ∀ val : Nat → BitVec w, evAccSum val (sTriples stk' (sp + 2)) = evAccSum val (sTriples sW sp) +
      (sc0.truncate w * val l0.toNat * accFac val r0.toNat +
       sc1.truncate w * val l1.toNat * accFac val r1.toNat) := by
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi1 : i = sp + 1
    · subst hi1; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        getD_set_ne (by omega), getD_set_eq (by simp [hstkL]; omega)]
      exact accEntryOk_pack hl1 hr1
    · rw [getD_set_ne (by omega), getD_set_ne (by omega)]; by_cases hi0 : i = sp
      · subst hi0; rw [getD_set_ne (by omega), getD_set_eq (by omega)]
        exact accEntryOk_pack hl0 hr0
      · rw [getD_set_ne (by omega), getD_set_ne (by omega)]; exact hsOk i (by omega)
  · rw [sTriples_succ, sTriples_succ, evAccSum_snoc, evAccSum_snoc]
    have hpre : sTriples stk' sp = sTriples sW sp := by
      dsimp [stk']; rw [sTriples_congr _ _ _ _ (by omega), sTriples_congr _ _ _ _ (by omega),
        sTriples_congr _ _ _ _ (by omega), sTriples_congr _ _ _ _ (by omega)]
    have hg0 : stk'.getD (2 * sp) 0#64 = packTids l0 r0 := by
      dsimp [stk']; rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
        getD_set_eq (by omega)]
    have hg1 : stk'.getD (2 * sp + 1) 0#64 = sc0 := by
      dsimp [stk']; rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq
        (by simp [hstkL]; omega)]
    have hg2 : stk'.getD (2 * (sp + 1)) 0#64 = packTids l1 r1 := by
      dsimp [stk']; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        getD_set_ne (by omega), getD_set_eq (by simp [hstkL]; omega)]
    have hg3 : stk'.getD (2 * (sp + 1) + 1) 0#64 = sc1 := by
      dsimp [stk']; rw [show 2 * (sp + 1) + 1 = 2 * sp + 3 by omega,
        getD_set_eq (by simp [hstkL]; omega)]
    rw [hpre, hg0, hg1, hg2, hg3, packTids_lo32, packTids_hi32, packTids_lo32, packTids_hi32,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans l0.isLt (by decide)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r0.isLt (by decide)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans l1.isLt (by decide)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r1.isLt (by decide))]
    ac_rfl
private theorem acc_carve0 {sp0 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hsF :
    sp0.toNat + 1024 + 24 * cap < 2 ^ 64) (hm : (region sp0 768 ⋆ region (sp0 + 800#64) 224 ⋆ R)
    m) : (sp0 + 512#64).toNat + 256 < 2 ^ 64 ∧ (sp0 + 768#64).toNat + 24 < 2 ^ 64 ∧
    (sp0 + 800#64).toNat + 24 < 2 ^ 64 ∧ ∃ stk0 : List (BitVec 64), stk0.length = 64 ∧
    ∃ u0 u1 u2 : BitVec 64, (array (t := i64) sp0 stk0 ⋆ region (sp0 + 512#64) 256 ⋆
    array (t := i64) (sp0 + 800#64) [u0, u1, u2] ⋆ region (sp0 + 824#64) 200 ⋆ R) m := by
  have h1 : (sp0 + 512#64).toNat + 256 < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (512#64).toNat = 512 from rfl]; omega), show (512#64).toNat =
      512 from rfl]; omega
  have h2 : (sp0 + 768#64).toNat + 24 < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (768#64).toNat = 768 from rfl]; omega), show (768#64).toNat =
      768 from rfl]; omega
  have h800 : (sp0 + 800#64).toNat + 224 < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (800#64).toNat = 800 from rfl]; omega), show (800#64).toNat =
      800 from rfl]; omega
  have h3 : (sp0 + 800#64).toNat + 24 < 2 ^ 64 := by omega
  have hm0 : (region sp0 768 ⋆ (region (sp0 + 800#64) 224 ⋆ R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨stk0, hstk0L, hmC1⟩ := region_carve_array64_frame (cnt := 64) (by decide) (by decide) hm0
  rw [bvp_arr64_eq, show BitVec.ofNat 64 (8 * 64) = 512#64 from rfl,
    show 768 - 8 * 64 = 256 from rfl] at hmC1
  have hmR2 : (region (sp0 + 800#64) 224 ⋆ (array (t := i64) sp0 stk0 ⋆ region (sp0 + 512#64) 256
      ⋆ R)) m := sep_cast hmC1 (by ac_rfl)
  obtain ⟨tmp2, htmp2L, hmC2⟩ := region_carve_array64_frame (cnt := 3) (by decide) (by decide) hmR2
  rw [bvp_arr64_eq, show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl,
    show 224 - 8 * 3 = 200 from rfl, show (sp0 + 800#64) + 24#64 = sp0 + 824#64 by
    rw [BitVec.add_assoc]; rfl] at hmC2
  match tmp2, htmp2L with
  | [u0, u1, u2], _ => exact ⟨h1, h2, h3, stk0, hstk0L, u0, u1, u2, sep_cast hmC2 (by ac_rfl)⟩
private theorem acc_uncarve_all {iP cP wP sp0 : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {F : Mem 64 → Prop} (sW aW : List (BitVec 64)) (tm0 tm1 tm2 tm3 u0 u1 u2 : BitVec 64)
    (m' : Mem 64) (hL : sW.length = 64) (hm' : (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256
    ⋆ bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [tm0,
    tm1, tm2, tm3] ⋆ array (t := i64) (sp0 + 800#64) [u0, u1, u2] ⋆ region (sp0 + 824#64) 200 ⋆
    array (t := i64) (sp0 + 1024#64) aW ⋆ F) m') : (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP
    st.toBytes ⋆ region sp0 768 ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ region
    (sp0 + 800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆ F) m' := by
  have h1 := acc_uncarve (sp0 := sp0) hL (m := m') (R := bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP
    st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆
    array (t := i64) (sp0 + 800#64) [u0, u1, u2] ⋆ region (sp0 + 824#64) 200 ⋆
    array (t := i64) (sp0 + 1024#64) aW ⋆ F) (sep_cast hm' (by ac_rfl))
  have h2 := acc_uncarve2 (sp0 := sp0) (u0 := u0) (u1 := u1) (u2 := u2) (m := m')
    (R := bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region sp0 768 ⋆
      array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆
      F) (sep_cast h1 (by ac_rfl))
  exact sep_cast h2 (by ac_rfl)
private theorem acc_init {d : DagView} {w : Nat} {rT : BitVec 32} {sign : BitVec 64} {stk0 : List
    (BitVec 64)} (hstk0L : stk0.length = 64) (hrLt : rT.toNat < d.nNodes) (hrS : d.nodeSortExt
    rT.toNat = .bv w) :
    let stkInit := (stk0.set 0 (packTids rT 0xFFFFFFFF#32)).set 1 sign
    (∀ i < (1#64 : BitVec 64).toNat, AccEntryOk d w (stkInit.getD (2 * i) 0#64)) ∧
    ∀ val : Nat → BitVec w, evAccSum val (sTriples stkInit (1#64 : BitVec 64).toNat) =
      sign.truncate w * val rT.toNat := by
  intro stkInit; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · obtain rfl : i = 0 := by change i < 1 at hi; omega
    dsimp only [stkInit]; rw [Nat.mul_zero, getD_set_ne (by decide), getD_set_eq (by omega)]
    exact accEntryOk_pack ⟨hrLt, hrS⟩ (Or.inl rfl)
  · dsimp only [stkInit]; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, sTriples_succ]
    change evAccSum val ([] ++ _) = _; rw [List.nil_append]; unfold evAccSum
    rw [List.foldl_cons, List.foldl_nil, BitVec.zero_add, Nat.mul_zero, getD_set_ne (by decide),
      getD_set_eq (by omega), getD_set_eq (by simp [hstk0L]), packTids_lo32, packTids_hi32,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rT.isLt (by decide)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by decide : (0xFFFFFFFF#32).toNat < 2 ^ 64)]
    change sign.truncate w * val rT.toNat * accFac val noneId.toNat = _
    rw [accFac_none, BitVec.mul_one]
private theorem acc_leaf {w cap acc : Nat} {env : Nat → BitVec w} {aW : List (BitVec 64)} {scBv cM
    m0M m1M : BitVec 64} {vt goalRhs sumRest : BitVec w} (hw : ValidWidth w) (haccLt : acc < cap)
    (hsoaL : aW.length = 3 * cap) (hmEv : evalTerm env ⟨cM, m0M, m1M⟩ = vt) (hsplit : evalPoly env
    (termsSlice aW cap 0 acc) + (sumRest + scBv.truncate w * vt * 1#w) = goalRhs) : evalPoly env
    (termsSlice (((aW.set acc (scBv * cM)).set (cap + acc) m0M).set (2 * cap + acc) m1M) cap 0 (acc
    + 1)) + sumRest = goalRhs := by
  rw [ts_wr_snoc aW cap acc (scBv * cM) m0M m1M haccLt (by omega), evalPoly_snoc]
  have ht : evalTerm env ⟨scBv * cM, m0M, m1M⟩ = scBv.truncate w * vt := by
    rw [← hmEv]; unfold evalTerm; dsimp only
    rw [truncate_mul (validWidth_le64 hw), BitVec.mul_assoc]
  rw [BitVec.mul_one] at hsplit; rw [ht, ← hsplit]; ac_rfl
private theorem acc_leaf2 {w cap acc : Nat} {env : Nat → BitVec w} {aW : List (BitVec 64)}
    {scBv c1 l0 l1 c2 r0 r1 : BitVec 64} {v1 v2 goalRhs sumRest : BitVec w} (hw : ValidWidth w)
    (haccLt : acc < cap) (hsoaL : aW.length = 3 * cap)
    (hm1V : monomValid l0 l1) (hm2V : monomValid r0 r1)
    (hm1Ev : evalTerm env ⟨c1, l0, l1⟩ = v1) (hm2Ev : evalTerm env ⟨c2, r0, r1⟩ = v2)
    (hsplit : evalPoly env (termsSlice aW cap 0 acc) + (sumRest + scBv.truncate w * v1 * v2) =
      goalRhs) :
    evalPoly env (termsSlice (((aW.set acc ((scBv * c1) * c2)).set (cap + acc) (l0 + r0)).set
      (2 * cap + acc) (l1 + r1)) cap 0 (acc + 1)) + sumRest = goalRhs := by
  rw [ts_wr_snoc aW cap acc ((scBv * c1) * c2) (l0 + r0) (l1 + r1) haccLt (by omega),
    evalPoly_snoc]
  have ht : evalTerm env ⟨(scBv * c1) * c2, l0 + r0, l1 + r1⟩ = scBv.truncate w * v1 * v2 := by
    rw [← hm1Ev, ← hm2Ev]; unfold evalTerm; dsimp only
    rw [truncate_mul (validWidth_le64 hw), truncate_mul (validWidth_le64 hw),
      evalMonom_add l0 l1 r0 r1 hm1V hm2V env]
    ac_rfl
  rw [ht, ← hsplit]; ac_rfl
private theorem scNeg_mul {w : Nat} (hw : ValidWidth w) (scBv : BitVec 64) (x : BitVec w) : (scBv *
    0xFFFFFFFFFFFFFFFF#64).truncate w * x = scBv.truncate w * -x := by
  rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw)]
  simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]
private theorem acc_pop {d : DagView} {w cap : Nat} {sW aW aW0 : List (BitVec 64)} {spB sp1 aB aL0
    sign : BitVec 64} {rT : BitVec 32} {vmT : List UInt32} (htotN32 : d.nNodes < 2 ^ 32)
    (hspLe : spB.toNat ≤ 32) (hspPos : 0 < spB.toNat) (hsp1Nat : sp1.toNat = spB.toNat - 1)
    (hsOk : ∀ i < spB.toNat, AccEntryOk d w (sW.getD (2 * i) 0#64))
    (hinv : ∀ val : Nat → BitVec w, IsBvHom d w val →
      let env := fun v => val (vmT.getD v 0).toNat
      evalPoly env (termsSlice aW cap 0 aB.toNat) + evAccSum val (sTriples sW spB.toNat) =
        evalPoly env (termsSlice aW0 cap 0 aL0.toNat) + sign.truncate w * val rT.toNat)
    (h0 : 2 * sp1.toNat < sW.length) (h1 : 2 * sp1.toNat + 1 < sW.length) :
    let pk := sW.getD (2 * sp1.toNat) 0#64; let scBv := sW.getD (2 * sp1.toNat + 1) 0#64
    let t1 := BitVec.setWidth 32 (pk &&& 0xFFFFFFFF#64)
    let t2 := BitVec.setWidth 32 (pk >>> (32 : Nat))
    sW[2 * sp1.toNat]'h0 = pk ∧ sW[2 * sp1.toNat + 1]'h1 = scBv ∧ t1.toNat < d.nNodes ∧
    d.nodeSortExt t1.toNat = .bv w ∧
    (t2.toNat = noneId.toNat ∨ (t2.toNat < d.nNodes ∧ d.nodeSortExt t2.toNat = .bv w)) ∧
    ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
      evalPoly env (termsSlice aW cap 0 aB.toNat) + (evAccSum val (sTriples sW sp1.toNat) +
        scBv.truncate w * val t1.toNat * accFac val t2.toNat) =
      evalPoly env (termsSlice aW0 cap 0 aL0.toNat) + sign.truncate w * val rT.toNat := by
  dsimp only
  have hg0 : sW[2 * sp1.toNat]'h0 = sW.getD (2 * sp1.toNat) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
  have hg1 : sW[2 * sp1.toNat + 1]'h1 = sW.getD (2 * sp1.toNat + 1) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have ⟨ht1Lt, ht1S, ht2Ok⟩ := hsOk sp1.toNat (by omega)
  have h1N := pk_lo_toNat (sW.getD (2 * sp1.toNat) 0#64)
  have h2N := pk_hi_toNat (sW.getD (2 * sp1.toNat) 0#64)
  have _ := htotN32
  refine ⟨hg0, hg1, by rwa [h1N], by rwa [h1N], by rwa [h2N], fun val hHom => ?_⟩
  have h := hinv val hHom
  rw [show spB.toNat = sp1.toNat + 1 by omega, sTriples_succ, evAccSum_snoc, ← h1N, ← h2N] at h
  exact h
private theorem refoc_node {iP cP sp0 wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState} {stk
    soa : List (BitVec 64)} {t0 t1 t2 t3 u0 u1 u2 : BitVec 64} {F : Mem 64 → Prop} {nid : Nat}
    {m : Mem 64} (hdag : RawDagFramed true iP in0 cP cert)
    (hnid : nid < rawNodeBound true in0 cert) (hm : (array (t := i64) sp0 stk ⋆
    (array (t := i64) (sp0 + 768#64) [t0, t1, t2, t3] ⋆ array (t := i64) (sp0 + 800#64) [u0, u1,
    u2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ (region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆
    bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 824#64) 200 ⋆ F))) m) :
    ∃ R, (bytes (rawNodeAddr iP cP in0 cert nid) (rawNodeRec in0 cert nid).toBytes ⋆ R) m := by
  have hmB : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
    bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [t0, t1, t2, t3] ⋆ array (t := i64)
    (sp0 + 800#64) [u0, u1, u2] ⋆ region (sp0 + 824#64) 200 ⋆ array (t := i64) (sp0 + 1024#64)
    soa ⋆ F)) m := sep_cast hm (by unfold cpcBufs; simp only [↓reduceIte]; ac_rfl)
  exact focus_rawNodeRec hdag hnid hmB
private def accRbase (sp0 iP cP wP : BitVec 64) (in0 cert : List UInt8) (st : CpcState)
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
  bytes wP st.toBytes ⋆ region (sp0 + 824#64) 200 ⋆ F
private def accFullMem (sp0 iP cP wP : BitVec 64) (in0 cert : List UInt8) (st : CpcState)
    (F : Mem 64 → Prop) (stk : List (BitVec 64)) (a b c0 d0 q0 q1 q2 : BitVec 64)
    (soa : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
  bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆
  array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
  array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
  region (sp0 + 824#64) 200 ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ F
private theorem acc_hm_st0 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆
       array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
       array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m) :
    (bytes wP st.toBytes ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆
      bytes cP cert ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by framecalc using hm
private theorem acc_hm_tmp0 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes wP st.toBytes ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
      bytes iP in0 ⋆ bytes cP cert ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m) :
    (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) sp0 stk ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accRbase]; framecalc using hm
private theorem acc_hm_stk0 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) sp0 stk ⋆ array
      (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    (array (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := sep_cast hm (by ac_rfl)
private theorem acc_hm_fullmem {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array
      (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem]; dsimp only [accRbase] at hm; framecalc using hm
private theorem acc_hm_st_m0 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array
      (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    (bytes wP st.toBytes ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆
      bytes cP cert ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accRbase] at hm; framecalc using hm
private theorem acc_hm_cl {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (bytes cP cert ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆
      bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; framecalc using hm
private theorem acc_hm_bl {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
      bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; unfold cpcBufs; simp only [↓reduceIte]; framecalc using hm
private theorem acc_hm_mon1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 768#64) [a, b, c0] ⋆ (array (t := i64) (sp0 + 768#64 + 24#64) [d0]
      ⋆ array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      region (sp0 + 824#64) 200 ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; rw [tmp4_eq (sp0 + 768#64) a b c0 d0] at hm; framecalc using hm
private theorem acc_hm_of_mon1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 768#64) [a, b, c0] ⋆ (array (t := i64) (sp0 + 768#64 + 24#64) [d0]
      ⋆ array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      region (sp0 + 824#64) 200 ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem]; rw [tmp4_eq (sp0 + 768#64) a b c0 d0]; framecalc using hm
private theorem acc_hm_mon2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ (array (t := i64) sp0 stk ⋆ array (t := i64)
      (sp0 + 768#64) [a, b, c0, d0] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; framecalc using hm
private theorem acc_hm_of_mon2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ (array (t := i64) sp0 stk ⋆ array (t := i64)
      (sp0 + 768#64) [a, b, c0, d0] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem]; framecalc using hm
private theorem acc_hm_full_soa {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem]; dsimp only [accRbase] at hm; framecalc using hm
private theorem acc_hm_full_soa2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem]; dsimp only [accRbase] at hm; framecalc using hm
private theorem acc_hm_tmp1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) (sp0 + 1024#64) soa ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; framecalc using hm
private theorem acc_hm_soa1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; framecalc using hm
private theorem acc_hm_tmp2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) (sp0 + 800#64) [q0, q1,
      q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; framecalc using hm
private theorem acc_hm_tmp2b {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0,
      d0] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; framecalc using hm
private theorem acc_hm_soa2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; framecalc using hm
private theorem acc_hm_stkl {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; framecalc using hm
private theorem acc_hm_end {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) (sp0 + 1024#64) soa ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
      bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F) m := by
  dsimp only [accRbase] at hm; framecalc using hm

private theorem acc_not_ule {x y : BitVec 64}
    (h : (Arg.var (t := .bool) (y.ule x, ()).fst).val = false) : x.toNat < y.toNat := by
  have h1 : ¬ y.toNat ≤ x.toNat := by dsimp [Arg.val] at h; simpa [BitVec.ule] using h
  omega

private theorem acc_not_ult {x y : BitVec 64}
    (h : (Arg.var (t := .bool) (BitVec.ult y x, ()).fst).val = false) : x.toNat ≤ y.toNat := by
  have h1 : ¬ y.toNat < x.toNat := by dsimp [Arg.val] at h; simpa [BitVec.ult] using h
  omega

private def mkVarLoop (nvB vmP : Val i64) (tid : Val i32)
    (k : Tup Val [i32, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i32, i64]]) (fun Js => Blocks.cons (fun (p : Tup Val [i32, i64]) =>
    .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var p.snd.fst, Arg.var nvB, ())) fun p1 =>
    .jnz (Arg.var p1.fst)
      (.group (sig := [[i32, i64]]) (fun _ => Blocks.cons (fun (q : Tup Val [i32, i64]) =>
        .jump Js.fst (Arg.var q.fst, Arg.var q.snd.fst, ())) Blocks.nil) fun Js' =>
        .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var p.snd.fst, ())) fun p2 =>
        .let_ (Op.mk (.shl i64) (Arg.var p2.fst, Arg.imm 2, ())) fun p3 =>
        .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (Arg.var vmP, Arg.var p3.fst, ())
          fun p4 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun p5 =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p4.fst, Arg.var p5.fst, ()))
          fun p6 =>
        .jnz (Arg.var p6.fst)
          (.jump Js'.fst (Arg.imm 1, Arg.var nvB, ()))
          (.let_ (Op.mk (.add i64) (Arg.var p.snd.fst, Arg.imm 1, ())) fun p7 =>
            .jump Js'.fst (Arg.var p.fst, Arg.var p7.fst, ())))
      (k p)) Blocks.nil) (fun Js => .jump Js.fst (Arg.imm 0, Arg.imm 0, ()))

private theorem acc_wp_var_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) {cP vmP nvB : BitVec 64}
    {cert : List UInt8} {vmO : Nat} (tid : BitVec 32) {k : Tup Val [i32, i64] → Expr Val Cont [i64]}
    {R : Mem 64 → Prop} (hnv16 : nvB.toNat ≤ 16)
    (hvmB : vmO + 4 * (1 + nvB.toNat) ≤ cert.length) (hvmP : vmP = cP + BitVec.ofNat 64 vmO)
    (hcF : cP.toNat + cert.length < 2 ^ 64) (hmCL : (bytes cP cert ⋆ R) ml)
    (hk : ∀ p : Tup Val [i32, i64], wp Γ Q X (k p) ml) :
    wp Γ Q X (mkVarLoop nvB vmP tid k) ml := by
  unfold mkVarLoop; c0_hstraight
  refine wp_loop_inv (ts := [i32, i64]) (fun (_, vC, ()) mlV => mlV = ml ∧ vC.toNat ≤ nvB.toNat)
    (fun (_, vC, ()) _ => nvB.toNat - vC.toNat)
    (fun Jv hJv => by c0fg; exact hJv (0#32, 0#64, ()) ml ⟨rfl, Nat.zero_le _⟩)
    (fun Jv (isVarC, vC, ()) mlV ⟨hmlV, hvLe⟩ ihV => ?_)
  subst mlV; c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => by exact hk (isVarC, vC, ()))
  have hvLt : vC.toNat < nvB.toNat := by
    dsimp [Arg.val] at hvLtB; simpa [BitVec.ult] using hvLtB
  have hvo := bvp_vm_off4 (vC := vC) (by omega)
  c0_hstep_nobound; c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
  refine ⟨cP, cert, vmO, _, hvmP, hcF, by rw [hvo]; omega, hmCL, ?_⟩; dsimp only; c0_hstraight
  refine wp_jnz_split'
    (fun _ => by c0f; exact ihV (1#32, nvB, ()) ml (by dsimp only; omega) ⟨rfl, Nat.le_refl _⟩)
    (fun _ => by
      c0f; have hv1 : (vC + 1#64).toNat = vC.toNat + 1 := inc_nat (by omega)
      exact ihV (isVarC, vC + 1#64, ()) ml (by dsimp only; rw [hv1]; omega) ⟨rfl, by omega⟩)

private def mkLeaf1 (wP vmP nvB cB aB sp0 scBv : Val i64) (t1V : Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 768, ())) fun tp =>
  .call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_read_monom"
    (Arg.var wP, Arg.var t1V, Arg.var vmP, Arg.var nvB, Arg.var (sp0 + 512), Arg.var tp.fst, ())
    fun rc =>
  .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rc.fst, Arg.imm 0, ())) fun bz =>
  .jnz (Arg.var bz.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) (
    .let_ (Op.mk (.mul i64) (Arg.var aB, Arg.imm 8, ())) fun o0 =>
    .let_ (Op.mk (.add i64) (Arg.var (sp0 + 1024), Arg.var o0.fst, ())) fun p0 =>
    .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
    .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun j0 =>
    .let_ (Op.mk (.add i64) (Arg.var (sp0 + 768), Arg.var j0.fst, ())) fun q0 =>
    .load i64 (Arg.var q0.fst) fun ld0 =>
    .let_ (Op.mk (.mul i64) (Arg.var scBv, Arg.var ld0, ())) fun pr =>
    .store (Arg.var pr.fst) (Arg.var p0.fst) (
      .let_ (Op.mk (.add i64) (Arg.var cB, Arg.var aB, ())) fun a1 =>
      .let_ (Op.mk (.mul i64) (Arg.var a1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var (sp0 + 1024), Arg.var o1.fst, ())) fun p1 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun j1 =>
      .let_ (Op.mk (.add i64) (Arg.var (sp0 + 768), Arg.var j1.fst, ())) fun q1 =>
      .load i64 (Arg.var q1.fst) fun ld1 =>
      .store (Arg.var ld1) (Arg.var p1.fst) (
        .let_ (Op.mk (.shl i64) (Arg.var cB, Arg.imm 1, ())) fun c2 =>
        .let_ (Op.mk (.add i64) (Arg.var c2.fst, Arg.var aB, ())) fun a2 =>
        .let_ (Op.mk (.mul i64) (Arg.var a2.fst, Arg.imm 8, ())) fun o2 =>
        .let_ (Op.mk (.add i64) (Arg.var (sp0 + 1024), Arg.var o2.fst, ())) fun p2 =>
        .let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun i2 =>
        .let_ (Op.mk (.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun j2 =>
        .let_ (Op.mk (.add i64) (Arg.var (sp0 + 768), Arg.var j2.fst, ())) fun q2 =>
        .load i64 (Arg.var q2.fst) fun ld2 =>
        .store (Arg.var ld2) (Arg.var p2.fst) k)))

private theorem acc_wp_leaf1 {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hMonom : Γ.Has "cpc_bv_read_monom" cpcBvReadMonomSpec) {wfMode : WfMode}
    {iP iL cP cL wP wL sp0 vmP nvB aB cB scBv : BitVec 64} {t1 : BitVec 32}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort}
    {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {st : CpcState}
    {vmO w : Nat} {sW aW : List (BitVec 64)} {tm0 tm1 tm2 tm3 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode iP cP in0 cert p rom c aS aSy aN)
    (hstEq : st = mkExpectedCpcState iP iL cP cL wP wL p c st.cur_depth) (hw : ValidWidth w)
    (hvmP : vmP = cP + BitVec.ofNat 64 vmO)
    (hvmO : RawBvpVmapOk ⟨p, c⟩ cert vmO nvB.toNat w)
    (ht1Lt : t1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht1S : (⟨p, c⟩ : DagView).nodeSortExt t1.toNat = .bv w)
    (hstkFit : (sp0 + 512#64).toNat + 256 < 2 ^ 64)
    (houtFit : (sp0 + 768#64).toNat + 24 < 2 ^ 64) (hc30 : cB.toNat < 2 ^ 30)
    (haLt : aB.toNat < cB.toNat) (hstkL : sW.length = 64) (hsoaL : aW.length = 3 * cB.toNat)
    (hmL : accFullMem sp0 iP cP wP in0 cert st F sW tm0 tm1 tm2 tm3 q0 q1 q2 aW ml)
    (hrF : ∀ sW' aW' t0' t1' t2' t3' u0 u1 u2 m', sW'.length = 64 → aW'.length = 3 * cB.toNat →
      accFullMem sp0 iP cP wP in0 cert st F sW' t0' t1' t2' t3' u0 u1 u2 aW' m' →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m')
    (hk : ∀ cM m0M m1M m2,
      let soa' := ((aW.set aB.toNat (scBv * cM)).set (cB.toNat + aB.toNat) m0M).set
        (2 * cB.toNat + aB.toNat) m1M
      accFullMem sp0 iP cP wP in0 cert st F sW cM m0M m1M tm3 q0 q1 q2 soa' m2 →
      (∀ val, IsBvHom ⟨p, c⟩ w val → evalTerm (fun v => val ((auxVmapTids (cert.drop vmO) 0
        nvB.toNat).getD v 0).toNat) { coeff := cM, m0 := m0M, m1 := m1M } = val t1.toNat) →
      wp Γ Q X k m2) :
    wp Γ Q X (mkLeaf1 wP vmP nvB cB aB sp0 scBv t1 k) ml := by
  unfold mkLeaf1
  have hmMon := acc_hm_mon1 hmL
  c0call hMonom
  refine ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aSy, aN, st, vmO, w, tm0, tm1,
    tm2, _, hctx, hstEq, hw, hvmP, hvmO, ht1Lt, ht1S, hstkFit, houtFit, hmMon, ?_⟩
  intro rcM cM m0M m1M m1 hrc01 hm1 hmonOk
  have hm1Full := acc_hm_of_mon1 hm1
  dsimp only; c0_hstraight; refine wp_jnz_split'
    (fun _ => by c0f; exact hrF sW aW cM m0M m1M tm3 q0 q1 q2 m1 hstkL hsoaL hm1Full)
    (fun hrcNe0B => ?_)
  have hrc1 : rcM = 1#64 :=
    hrc01.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrcNe0B; exact hrcNe0B))
  have hmTmp1 := acc_hm_tmp1 hm1Full; have hmSoa1 := acc_hm_soa1 hm1Full
  obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30 haLt
  c0s; refine wp_ld64 (sp0 + 768#64) 0 (by simp) hmTmp1 (by dsimp [Arg.val]; simp) ?_
  dsimp only [List.getElem_cons_zero]
  c0s; refine bvp_wp_st64 (sp0 + 1024#64) aB.toNat (by omega) hmSoa1
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx0) fun m2a hm2a => ?_
  let soa1a := aW.set aB.toNat (scBv * cM)
  change (array (t := i64) (sp0 + 1024#64) soa1a ⋆ _) m2a at hm2a
  have hmTmp2a : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64) (sp0 +
    1024#64) soa1a ⋆ array (t := i64) sp0 sW ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
    accRbase sp0 iP cP wP in0 cert st F)) m2a := sep_cast hm2a (by ac_rfl)
  c0s; refine wp_ld64 (sp0 + 768#64) 1 (by simp) hmTmp2a (by dsimp [Arg.val]; rfl) ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  c0s; refine bvp_wp_st64 (sp0 + 1024#64) (cB.toNat + aB.toNat) (by simp [soa1a, hsoaL]; omega)
    hm2a (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx1) fun m2b hm2b => ?_
  let soa1b := soa1a.set (cB.toNat + aB.toNat) m0M
  change (array (t := i64) (sp0 + 1024#64) soa1b ⋆ _) m2b at hm2b
  have hmTmp2b : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64) (sp0 +
    1024#64) soa1b ⋆ array (t := i64) sp0 sW ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
    accRbase sp0 iP cP wP in0 cert st F)) m2b := sep_cast hm2b (by ac_rfl)
  c0s; refine wp_ld64 (sp0 + 768#64) 2 (by simp) hmTmp2b (by dsimp [Arg.val]; rfl) ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  c0s; refine bvp_wp_st64 (sp0 + 1024#64) (2 * cB.toNat + aB.toNat)
    (by simp [soa1b, soa1a, hsoaL]; omega) hm2b
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx2) fun m2 hm2 => ?_
  let soa' := soa1b.set (2 * cB.toNat + aB.toNat) m1M
  change (array (t := i64) (sp0 + 1024#64) soa' ⋆ _) m2 at hm2
  exact hk cM m0M m1M m2 (acc_hm_full_soa hm2) (hmonOk hrc1).2

private def mkLeaf2 (wP vmP nvB cB aB sp0 scBv : Val i64) (t1V t2V : Val i32)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 800, ())) fun tp1 =>
  .call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_read_monom"
    (Arg.var wP, Arg.var t1V, Arg.var vmP, Arg.var nvB, Arg.var (sp0 + 512), Arg.var tp1.fst, ())
    fun rc1 =>
  .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rc1.fst, Arg.imm 0, ())) fun b1 =>
  .jnz (Arg.var b1.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) (
    .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.imm 768, ())) fun tp2 =>
    .call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "cpc_bv_read_monom"
      (Arg.var wP, Arg.var t2V, Arg.var vmP, Arg.var nvB, Arg.var (sp0 + 512), Arg.var tp2.fst,
        ()) fun rc2 =>
    .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rc2.fst, Arg.imm 0, ())) fun b2 =>
    .jnz (Arg.var b2.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) (
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun l1i =>
      .let_ (Op.mk (.mul i64) (Arg.var l1i.fst, Arg.imm 8, ())) fun l1o =>
      .let_ (Op.mk (.add i64) (Arg.var (sp0 + 800), Arg.var l1o.fst, ())) fun l1a =>
      .load i64 (Arg.var l1a.fst) fun l1 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun r1i =>
      .let_ (Op.mk (.mul i64) (Arg.var r1i.fst, Arg.imm 8, ())) fun r1o =>
      .let_ (Op.mk (.add i64) (Arg.var (sp0 + 768), Arg.var r1o.fst, ())) fun r1a =>
      .load i64 (Arg.var r1a.fst) fun r1 =>
      .let_ (Op.mk (.add i64) (Arg.var l1, Arg.var r1, ())) fun m0 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun l2i =>
      .let_ (Op.mk (.mul i64) (Arg.var l2i.fst, Arg.imm 8, ())) fun l2o =>
      .let_ (Op.mk (.add i64) (Arg.var (sp0 + 800), Arg.var l2o.fst, ())) fun l2a =>
      .load i64 (Arg.var l2a.fst) fun l2 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun r2i =>
      .let_ (Op.mk (.mul i64) (Arg.var r2i.fst, Arg.imm 8, ())) fun r2o =>
      .let_ (Op.mk (.add i64) (Arg.var (sp0 + 768), Arg.var r2o.fst, ())) fun r2a =>
      .load i64 (Arg.var r2a.fst) fun r2 =>
      .let_ (Op.mk (.add i64) (Arg.var l2, Arg.var r2, ())) fun m1 =>
      .let_ (Op.mk (.or i64) (Arg.var m0.fst, Arg.var m1.fst, ())) fun mm =>
      .let_ (Op.mk (.and i64) (Arg.var mm.fst, Arg.imm 0x8080808080808080, ())) fun ov =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var ov.fst, Arg.imm 0, ())) fun bov =>
      .jnz (Arg.var bov.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) (
        .let_ (Op.mk (.mul i64) (Arg.var aB, Arg.imm 8, ())) fun o0 =>
        .let_ (Op.mk (.add i64) (Arg.var (sp0 + 1024), Arg.var o0.fst, ())) fun p0 =>
        .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun c1i =>
        .let_ (Op.mk (.mul i64) (Arg.var c1i.fst, Arg.imm 8, ())) fun c1o =>
        .let_ (Op.mk (.add i64) (Arg.var (sp0 + 800), Arg.var c1o.fst, ())) fun c1a =>
        .load i64 (Arg.var c1a.fst) fun c1 =>
        .let_ (Op.mk (.mul i64) (Arg.var scBv, Arg.var c1, ())) fun sc1 =>
        .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun c2i =>
        .let_ (Op.mk (.mul i64) (Arg.var c2i.fst, Arg.imm 8, ())) fun c2o =>
        .let_ (Op.mk (.add i64) (Arg.var (sp0 + 768), Arg.var c2o.fst, ())) fun c2a =>
        .load i64 (Arg.var c2a.fst) fun c2 =>
        .let_ (Op.mk (.mul i64) (Arg.var sc1.fst, Arg.var c2, ())) fun c12 =>
        .store (Arg.var c12.fst) (Arg.var p0.fst) (
          .let_ (Op.mk (.add i64) (Arg.var cB, Arg.var aB, ())) fun a1 =>
          .let_ (Op.mk (.mul i64) (Arg.var a1.fst, Arg.imm 8, ())) fun o1 =>
          .let_ (Op.mk (.add i64) (Arg.var (sp0 + 1024), Arg.var o1.fst, ())) fun p1 =>
          .store (Arg.var m0.fst) (Arg.var p1.fst) (
            .let_ (Op.mk (.shl i64) (Arg.var cB, Arg.imm 1, ())) fun c2s =>
            .let_ (Op.mk (.add i64) (Arg.var c2s.fst, Arg.var aB, ())) fun a2 =>
            .let_ (Op.mk (.mul i64) (Arg.var a2.fst, Arg.imm 8, ())) fun o2 =>
            .let_ (Op.mk (.add i64) (Arg.var (sp0 + 1024), Arg.var o2.fst, ())) fun p2 =>
            .store (Arg.var m1.fst) (Arg.var p2.fst) k)))))

private theorem acc_wp_leaf2 {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hMonom : Γ.Has "cpc_bv_read_monom" cpcBvReadMonomSpec) {wfMode : WfMode}
    {iP iL cP cL wP wL sp0 vmP nvB aB cB scBv : BitVec 64} {t1 t2 : BitVec 32}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort}
    {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {st : CpcState}
    {vmO w : Nat} {sW aW : List (BitVec 64)} {tm0 tm1 tm2 tm3 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode iP cP in0 cert p rom c aS aSy aN)
    (hstEq : st = mkExpectedCpcState iP iL cP cL wP wL p c st.cur_depth) (hw : ValidWidth w)
    (hvmP : vmP = cP + BitVec.ofNat 64 vmO)
    (hvmO : RawBvpVmapOk ⟨p, c⟩ cert vmO nvB.toNat w)
    (ht1Lt : t1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht1S : (⟨p, c⟩ : DagView).nodeSortExt t1.toNat = .bv w)
    (ht2Lt : t2.toNat < (⟨p, c⟩ : DagView).nNodes)
    (ht2S : (⟨p, c⟩ : DagView).nodeSortExt t2.toNat = .bv w)
    (hstkFit : (sp0 + 512#64).toNat + 256 < 2 ^ 64)
    (houtFit : (sp0 + 768#64).toNat + 24 < 2 ^ 64)
    (hout2Fit : (sp0 + 800#64).toNat + 24 < 2 ^ 64) (hc30 : cB.toNat < 2 ^ 30)
    (haLt : aB.toNat < cB.toNat) (hstkL : sW.length = 64) (hsoaL : aW.length = 3 * cB.toNat)
    (hmL : accFullMem sp0 iP cP wP in0 cert st F sW tm0 tm1 tm2 tm3 q0 q1 q2 aW ml)
    (hrF : ∀ sW' aW' t0' t1' t2' t3' u0 u1 u2 m', sW'.length = 64 → aW'.length = 3 * cB.toNat →
      accFullMem sp0 iP cP wP in0 cert st F sW' t0' t1' t2' t3' u0 u1 u2 aW' m' →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m')
    (hk : ∀ c1 l0 l1 c2 r0 r1 m3,
      let soa' := ((aW.set aB.toNat ((scBv * c1) * c2)).set (cB.toNat + aB.toNat) (l0 + r0)).set
        (2 * cB.toNat + aB.toNat) (l1 + r1)
      accFullMem sp0 iP cP wP in0 cert st F sW c2 r0 r1 tm3 c1 l0 l1 soa' m3 →
      monomValid l0 l1 → monomValid r0 r1 →
      (∀ val, IsBvHom ⟨p, c⟩ w val → evalTerm (fun v => val ((auxVmapTids (cert.drop vmO) 0
        nvB.toNat).getD v 0).toNat) { coeff := c1, m0 := l0, m1 := l1 } = val t1.toNat) →
      (∀ val, IsBvHom ⟨p, c⟩ w val → evalTerm (fun v => val ((auxVmapTids (cert.drop vmO) 0
        nvB.toNat).getD v 0).toNat) { coeff := c2, m0 := r0, m1 := r1 } = val t2.toNat) →
      wp Γ Q X k m3) :
    wp Γ Q X (mkLeaf2 wP vmP nvB cB aB sp0 scBv t1 t2 k) ml := by
  unfold mkLeaf2
  have hmMon1 := acc_hm_mon2 hmL
  c0call hMonom
  refine ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aSy, aN, st, vmO, w, q0, q1,
    q2, _, hctx, hstEq, hw, hvmP, hvmO, ht1Lt, ht1S, hstkFit, hout2Fit, hmMon1, ?_⟩
  intro rc1 c1 l0 l1 m1 hrc1_01 hm1 hmon1Ok
  have hm1Full := acc_hm_of_mon2 hm1
  dsimp only; c0_hstraight; refine wp_jnz_split'
    (fun _ => by c0f; exact hrF sW aW tm0 tm1 tm2 tm3 c1 l0 l1 m1 hstkL hsoaL hm1Full)
    (fun hrc1Ne0B => ?_)
  have hrc1 : rc1 = 1#64 :=
    hrc1_01.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrc1Ne0B; exact hrc1Ne0B))
  obtain ⟨hm1V, hm1Ev⟩ := hmon1Ok hrc1
  have hmMon2 := acc_hm_mon1 hm1Full
  c0call hMonom
  refine ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aSy, aN, st, vmO, w, tm0, tm1,
    tm2, _, hctx, hstEq, hw, hvmP, hvmO, ht2Lt, ht2S, hstkFit, houtFit, hmMon2, ?_⟩
  intro rc2 c2 r0 r1 m2 hrc2_01 hm2 hmon2Ok
  have hm2Full := acc_hm_of_mon1 hm2
  dsimp only; c0_hstraight; refine wp_jnz_split'
    (fun _ => by c0f; exact hrF sW aW c2 r0 r1 tm3 c1 l0 l1 m2 hstkL hsoaL hm2Full)
    (fun hrc2Ne0B => ?_)
  have hrc2 : rc2 = 1#64 :=
    hrc2_01.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrc2Ne0B; exact hrc2Ne0B))
  obtain ⟨hm2V, hm2Ev⟩ := hmon2Ok hrc2
  have hrFL2 : Q (0xFFFFFFFFFFFFFFFF#64, ()) m2 :=
    hrF sW aW c2 r0 r1 tm3 c1 l0 l1 m2 hstkL hsoaL hm2Full
  have hmTmp2 := acc_hm_tmp2 hm2Full; have hmTmp2b := acc_hm_tmp2b hm2Full
  c0s; refine wp_ld64 (sp0 + 800#64) 1 (by simp) hmTmp2b
    (by dsimp [Arg.val]; exact congrArg ((sp0 + 800#64) + ·) (by decide)) ?_
  c0s; refine wp_ld64 (sp0 + 768#64) 1 (by simp) hmTmp2 (by dsimp [Arg.val]; rfl) ?_
  c0s; refine wp_ld64 (sp0 + 800#64) 2 (by simp) hmTmp2b
    (by dsimp [Arg.val]; exact congrArg ((sp0 + 800#64) + ·) (by decide)) ?_
  c0s; refine wp_ld64 (sp0 + 768#64) 2 (by simp) hmTmp2 (by dsimp [Arg.val]; rfl) ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0fg; exact hrFL2) (fun _ => ?_)
  have hmSoa2 := acc_hm_soa2 hm2Full
  obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30 haLt
  c0s; refine wp_ld64 (sp0 + 800#64) 0 (by simp) hmTmp2b (by dsimp [Arg.val]; simp) ?_
  c0s; refine wp_ld64 (sp0 + 768#64) 0 (by simp) hmTmp2 (by dsimp [Arg.val]; simp) ?_
  dsimp only [List.getElem_cons_zero]
  c0s; refine bvp_wp_st64 (sp0 + 1024#64) aB.toNat (by omega) hmSoa2
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx0) fun m3a hm3a => ?_
  let soa2a := aW.set aB.toNat ((scBv * c1) * c2)
  c0s; refine bvp_wp_st64 (sp0 + 1024#64) (cB.toNat + aB.toNat) (by simp [hsoaL]; omega)
    hm3a (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx1) fun m3b hm3b => ?_
  let soa2b := soa2a.set (cB.toNat + aB.toNat) (l0 + r0)
  c0s; refine bvp_wp_st64 (sp0 + 1024#64) (2 * cB.toNat + aB.toNat) (by simp [hsoaL]; omega) hm3b
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx2) fun m3 hm3 => ?_
  let soa' := soa2b.set (2 * cB.toNat + aB.toNat) (l1 + r1)
  change (array (t := i64) (sp0 + 1024#64) soa' ⋆ _) m3 at hm3
  exact hk c1 l0 l1 c2 r0 r1 m3 (acc_hm_full_soa2 hm3) hm1V hm2V hm1Ev hm2Ev

private def mkPush2R (sub : Bool) (sp0 sp1 scBv : Val i64) (t1V : Val i32) (t2Addr : Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (Arg.var t1V, ())) fun lo1 =>
  .let_ (Op.mk (.shl i64) (Arg.var sp1, Arg.imm 1, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 8, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p2.fst, ())) fun p3 =>
  .load i32 (Arg.var t2Addr) fun ld0 =>
  .let_ (Op.mk (.zext 32 64) (Arg.var ld0, ())) fun p4 =>
  .let_ (Op.mk (.shl i64) (Arg.var p4.fst, Arg.imm 32, ())) fun p5 =>
  .let_ (Op.mk (.or i64) (Arg.var lo1.fst, Arg.var p5.fst, ())) fun p6 =>
  .store (Arg.var p6.fst) (Arg.var p3.fst) (
    .let_ (Op.mk (.shl i64) (Arg.var sp1, Arg.imm 1, ())) fun p7 =>
    .let_ (Op.mk (.add i64) (Arg.var p7.fst, Arg.imm 1, ())) fun p8 =>
    .let_ (Op.mk (.mul i64) (Arg.var p8.fst, Arg.imm 8, ())) fun p9 =>
    .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p9.fst, ())) fun p10 =>
    .store (Arg.var scBv) (Arg.var p10.fst) (
      .let_ (Op.mk (.add i64) (Arg.var sp1, Arg.imm 1, ())) fun p11 =>
      .let_ (Op.mk (.shl i64) (Arg.var p11.fst, Arg.imm 1, ())) fun p12 =>
      .let_ (Op.mk (.mul i64) (Arg.var p12.fst, Arg.imm 8, ())) fun p13 =>
      .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p13.fst, ())) fun p14 =>
      .let_ (Op.mk (.add i64) (Arg.var t2Addr, Arg.imm 4, ())) fun p15 =>
      .load i32 (Arg.var p15.fst) fun ld1 =>
      .let_ (Op.mk (.zext 32 64) (Arg.var ld1, ())) fun p16 =>
      .let_ (Op.mk (.shl i64) (Arg.var p16.fst, Arg.imm 32, ())) fun p17 =>
      .let_ (Op.mk (.or i64) (Arg.var lo1.fst, Arg.var p17.fst, ())) fun p18 =>
      .store (Arg.var p18.fst) (Arg.var p14.fst) (
        .let_ (Op.mk (.add i64) (Arg.var sp1, Arg.imm 1, ())) fun p19 =>
        .let_ (Op.mk (.shl i64) (Arg.var p19.fst, Arg.imm 1, ())) fun p20 =>
        .let_ (Op.mk (.add i64) (Arg.var p20.fst, Arg.imm 1, ())) fun p21 =>
        .let_ (Op.mk (.mul i64) (Arg.var p21.fst, Arg.imm 8, ())) fun p22 =>
        .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p22.fst, ())) fun p23 =>
        if sub then
          .let_ (Op.mk (.mul i64) (Arg.var scBv, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p24 =>
            .store (Arg.var p24.fst) (Arg.var p23.fst) k
        else
          .store (Arg.var scBv) (Arg.var p23.fst) k)))

private theorem acc_wp_push2R {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (sub : Bool) {iP cP wP sp0 sp1 scBv : BitVec 64} {t1 a0 a1 : BitVec 32} {t2 : Nat}
    {in0 cert : List UInt8} {st : CpcState} {sW aW : List (BitVec 64)}
    {tm0 tm1 tm2 tm3 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    {Rnode : Mem 64 → Prop} (hsp2Le : sp1.toNat + 2 ≤ 32) (hstkL : sW.length = 64)
    (hdag : RawDagFramed true iP in0 cP cert) (ht2Lt : t2 < rawNodeBound true in0 cert)
    (ha0Eq : (rawNodeRec in0 cert t2).a0 = a0) (ha1Eq : (rawNodeRec in0 cert t2).a1 = a1)
    (hmN : (bytes (rawNodeAddr iP cP in0 cert t2) (rawNodeRec in0 cert t2).toBytes ⋆ Rnode) ml)
    (hmL : accFullMem sp0 iP cP wP in0 cert st F sW tm0 tm1 tm2 tm3 q0 q1 q2 aW ml)
    (hk : ∀ m1,
      let sc2 := if sub then scBv * 0xFFFFFFFFFFFFFFFF#64 else scBv
      let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 a0)).set (2 * sp1.toNat + 1) scBv).set
        (2 * sp1.toNat + 2) (packTids t1 a1)).set (2 * sp1.toNat + 3) sc2
      accFullMem sp0 iP cP wP in0 cert st F stk' tm0 tm1 tm2 tm3 q0 q1 q2 aW m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (mkPush2R sub sp0 sp1 scBv t1 (rawNodeAddr iP cP in0 cert t2) k) ml := by
  have ⟨hsh0, hsh1, hsh2, hsh3⟩ := acc_shl1 (sp1 := sp1) (by omega)
  have hmStkL := acc_hm_stkl hmL; let raw2 := rawNodeRec in0 cert t2
  unfold mkPush2R; c0s
  refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw2.slice_a0 ?_
  rw [ha0Eq]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
  c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1b hm1b => ?_
  obtain ⟨_, hmNb⟩ := refoc_node hdag ht2Lt hm1b
  c0s; refine wp_load_bytes_off 4 rfl (by decide) hmNb rfl rlen rlen raw2.slice_a1 ?_
  rw [ha1Eq]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 2) (by simp [hstkL]; omega) hm1b
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh2) fun m1c hm1c => ?_
  cases sub
  · c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) (by simp [hstkL]; omega) hm1c
      (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh3) fun m1 hm1 => ?_
    let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 a0)).set (2 * sp1.toNat + 1) scBv).set
      (2 * sp1.toNat + 2) (packTids t1 a1)).set (2 * sp1.toNat + 3) scBv
    change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
    exact hk m1 (acc_hm_fullmem hm1)
  · c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) (by simp [hstkL]; omega) hm1c
      (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh3) fun m1 hm1 => ?_
    let sc2 := scBv * 0xFFFFFFFFFFFFFFFF#64
    let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 a0)).set (2 * sp1.toNat + 1) scBv).set
      (2 * sp1.toNat + 2) (packTids t1 a1)).set (2 * sp1.toNat + 3) sc2
    change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
    exact hk m1 (acc_hm_fullmem hm1)

private def mkPush2L (sub : Bool) (sp0 sp1 scBv : Val i64) (t2V : Val i32) (t1Addr : Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.zext 32 64) (Arg.var t2V, ())) fun zt2 =>
  .let_ (Op.mk (.shl i64) (Arg.var zt2.fst, Arg.imm 32, ())) fun hi2 =>
  .let_ (Op.mk (.shl i64) (Arg.var sp1, Arg.imm 1, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 8, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p2.fst, ())) fun p3 =>
  .load i32 (Arg.var t1Addr) fun ld0 =>
  .let_ (Op.mk (.zext 32 64) (Arg.var ld0, ())) fun p4 =>
  .let_ (Op.mk (.or i64) (Arg.var p4.fst, Arg.var hi2.fst, ())) fun p5 =>
  .store (Arg.var p5.fst) (Arg.var p3.fst) (
    .let_ (Op.mk (.shl i64) (Arg.var sp1, Arg.imm 1, ())) fun p6 =>
    .let_ (Op.mk (.add i64) (Arg.var p6.fst, Arg.imm 1, ())) fun p7 =>
    .let_ (Op.mk (.mul i64) (Arg.var p7.fst, Arg.imm 8, ())) fun p8 =>
    .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p8.fst, ())) fun p9 =>
    .store (Arg.var scBv) (Arg.var p9.fst) (
      .let_ (Op.mk (.add i64) (Arg.var sp1, Arg.imm 1, ())) fun p10 =>
      .let_ (Op.mk (.shl i64) (Arg.var p10.fst, Arg.imm 1, ())) fun p11 =>
      .let_ (Op.mk (.mul i64) (Arg.var p11.fst, Arg.imm 8, ())) fun p12 =>
      .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p12.fst, ())) fun p13 =>
      .let_ (Op.mk (.add i64) (Arg.var t1Addr, Arg.imm 4, ())) fun p14 =>
      .load i32 (Arg.var p14.fst) fun ld1 =>
      .let_ (Op.mk (.zext 32 64) (Arg.var ld1, ())) fun p15 =>
      .let_ (Op.mk (.or i64) (Arg.var p15.fst, Arg.var hi2.fst, ())) fun p16 =>
      .store (Arg.var p16.fst) (Arg.var p13.fst) (
        .let_ (Op.mk (.add i64) (Arg.var sp1, Arg.imm 1, ())) fun p17 =>
        .let_ (Op.mk (.shl i64) (Arg.var p17.fst, Arg.imm 1, ())) fun p18 =>
        .let_ (Op.mk (.add i64) (Arg.var p18.fst, Arg.imm 1, ())) fun p19 =>
        .let_ (Op.mk (.mul i64) (Arg.var p19.fst, Arg.imm 8, ())) fun p20 =>
        .let_ (Op.mk (.add i64) (Arg.var sp0, Arg.var p20.fst, ())) fun p21 =>
        if sub then
          .let_ (Op.mk (.mul i64) (Arg.var scBv, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p22 =>
            .store (Arg.var p22.fst) (Arg.var p21.fst) k
        else
          .store (Arg.var scBv) (Arg.var p21.fst) k)))

private theorem acc_wp_push2L {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (sub : Bool) {iP cP wP sp0 sp1 scBv : BitVec 64} {t2 a0 a1 : BitVec 32} {t1 : Nat}
    {in0 cert : List UInt8} {st : CpcState} {sW aW : List (BitVec 64)}
    {tm0 tm1 tm2 tm3 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    {Rnode : Mem 64 → Prop} (hsp2Le : sp1.toNat + 2 ≤ 32) (hstkL : sW.length = 64)
    (hdag : RawDagFramed true iP in0 cP cert) (ht1Lt : t1 < rawNodeBound true in0 cert)
    (ha0Eq : (rawNodeRec in0 cert t1).a0 = a0) (ha1Eq : (rawNodeRec in0 cert t1).a1 = a1)
    (hmN : (bytes (rawNodeAddr iP cP in0 cert t1) (rawNodeRec in0 cert t1).toBytes ⋆ Rnode) ml)
    (hmL : accFullMem sp0 iP cP wP in0 cert st F sW tm0 tm1 tm2 tm3 q0 q1 q2 aW ml)
    (hk : ∀ m1,
      let sc2 := if sub then scBv * 0xFFFFFFFFFFFFFFFF#64 else scBv
      let stk' := (((sW.set (2 * sp1.toNat) (packTids a0 t2)).set (2 * sp1.toNat + 1) scBv).set
        (2 * sp1.toNat + 2) (packTids a1 t2)).set (2 * sp1.toNat + 3) sc2
      accFullMem sp0 iP cP wP in0 cert st F stk' tm0 tm1 tm2 tm3 q0 q1 q2 aW m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (mkPush2L sub sp0 sp1 scBv t2 (rawNodeAddr iP cP in0 cert t1) k) ml := by
  have ⟨hsh0, hsh1, hsh2, hsh3⟩ := acc_shl1 (sp1 := sp1) (by omega)
  have hmStkL := acc_hm_stkl hmL; let raw1 := rawNodeRec in0 cert t1
  unfold mkPush2L; c0s
  refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw1.slice_a0 ?_
  rw [ha0Eq]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
  c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1b hm1b => ?_
  obtain ⟨_, hmNb⟩ := refoc_node hdag ht1Lt hm1b
  c0s; refine wp_load_bytes_off 4 rfl (by decide) hmNb rfl rlen rlen raw1.slice_a1 ?_
  rw [ha1Eq]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 2) (by simp [hstkL]; omega) hm1b
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh2) fun m1c hm1c => ?_
  cases sub
  · c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) (by simp [hstkL]; omega) hm1c
      (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh3) fun m1 hm1 => ?_
    let stk' := (((sW.set (2 * sp1.toNat) (packTids a0 t2)).set (2 * sp1.toNat + 1) scBv).set
      (2 * sp1.toNat + 2) (packTids a1 t2)).set (2 * sp1.toNat + 3) scBv
    change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
    exact hk m1 (acc_hm_fullmem hm1)
  · c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) (by simp [hstkL]; omega) hm1c
      (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh3) fun m1 hm1 => ?_
    let sc2 := scBv * 0xFFFFFFFFFFFFFFFF#64
    let stk' := (((sW.set (2 * sp1.toNat) (packTids a0 t2)).set (2 * sp1.toNat + 1) scBv).set
      (2 * sp1.toNat + 2) (packTids a1 t2)).set (2 * sp1.toNat + 3) sc2
    change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
    exact hk m1 (acc_hm_fullmem hm1)

public theorem cpc_bv_accum_expr_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hMonom : Γ.Has "cpc_bv_read_monom"
    cpcBvReadMonomSpec) : ∀ xs m Q X, cpcBvAccumExprSpec xs m Q X → Func.wp Γ cpc_bv_accum_expr_body
    xs m Q X := by
  rintro ⟨wP, rT, sign, vmP, nvAndCap, sp0, ⟨⟩⟩ m Q X ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p,
    rom, c, aS, aSy, aN, st, vmO, w, t0, t1, t2, aL0, aW0, F, hctx, hstEq, hw, hvmP, hvmO, hrLt,
    hrS, hcP, hc30, hsoa0L, hacc0Le, hsF, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let nvB := nvAndCap &&& 0xFFFFFFFF#64; let cB := nvAndCap >>> 32
  let vmT := auxVmapTids (cert.drop vmO) 0 nvB.toNat; rcases hvmO with ⟨hnv16, hvmB, hvmapTidsOk⟩
  have hnv16' : nvB.toNat ≤ 16 := hnv16; have hc30' : cB.toNat < 2 ^ 30 := hc30
  have hvmB' : vmO + 4 * (1 + nvB.toNat) ≤ cert.length := hvmB
  have hvmO' : RawBvpVmapOk d cert vmO nvB.toNat w := ⟨hnv16, hvmB, hvmapTidsOk⟩
  obtain ⟨hdag, hcF, htotN32, hnbE, hstIn0, hstCert, hsTN⟩ := acc_ctx hctx hstEq
  have hnnNone : d.nNodes < noneId.toNat := nNodes_lt_noneId hdag hnbE
  obtain ⟨hstkMulFit, houtFit, hout2Fit, stk0, hstk0L, u0, u1, u2, hmCarv⟩ := acc_carve0 hsF
    (m := m) (R := bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆
      array (t := i64) (sp0 + 768#64) [t0, t1, t2, aL0] ⋆ array (t := i64) (sp0 + 1024#64) aW0 ⋆
      F) (sep_cast hm (by ac_rfl))
  let Rbase := accRbase sp0 iP cP wP in0 cert st F
  let FullMem := accFullMem sp0 iP cP wP in0 cert st F
  have hmSt0 := acc_hm_st0 hmCarv
  have hmTmp0 := acc_hm_tmp0 hmSt0
  have hmStk0 := acc_hm_stk0 hmTmp0
  unfold Func.wp cpc_bv_accum_expr_body; c0s; refine wp_load_state_0 hmSt0 rfl ?_; c0s; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0s; rw [hstCert]; c0s
  refine wp_ld64 (sp0 + 768#64) 3 (by simp) hmTmp0 (by dsimp [Arg.val]; rfl) ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; c0s
  refine bvp_wp_st64 sp0 0 (by omega) hmStk0 (by dsimp [Arg.val]; simp) fun m0a hm0a => ?_
  c0s; refine bvp_wp_st64 sp0 1 (by simp [hstk0L]) hm0a (by dsimp [Arg.val]; rfl) fun m0 hm0 => ?_
  let stkInit := (stk0.set 0 (packTids rT 0xFFFFFFFF#32)).set 1 sign
  change (array (t := i64) sp0 stkInit ⋆ _) m0 at hm0
  have hmSt_m0 := acc_hm_st_m0 hm0
  c0s; refine wp_load_state_u32 108 hmSt_m0 (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes
    ?_; rw [hsTN]; c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i64]) (fun (aB, spB, bB, ()) ml =>
      spB.toNat ≤ 32 ∧ aL0.toNat ≤ aB.toNat ∧ aB.toNat ≤ cB.toNat ∧
      ∃ (sW aW : List (BitVec 64)) (tm0 tm1 tm2 tm3 q0 q1 q2 : BitVec 64), sW.length = 64 ∧
        aW.length = 3 * cB.toNat ∧ FullMem sW tm0 tm1 tm2 tm3 q0 q1 q2 aW ml ∧
        (∀ i < spB.toNat, AccEntryOk d w (sW.getD (2 * i) 0#64)) ∧
        ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
          evalPoly env (termsSlice aW cB.toNat 0 aB.toNat) + evAccSum val (sTriples sW spB.toNat) =
            evalPoly env (termsSlice aW0 cB.toNat 0 aL0.toNat) + sign.truncate w * val rT.toNat)
    (fun (_, _, bB, ()) _ => bB.toNat)
    (fun J hJ => by
      c0fg; obtain ⟨hok0, hev0⟩ := acc_init (sign := sign) hstk0L hrLt hrS
      exact hJ (aL0, 1#64, _, ()) m0 ⟨by decide, Nat.le_refl _, hacc0Le, stkInit, aW0, t0, t1, t2,
        aL0, u0, u1, u2, by simp [stkInit, hstk0L], hsoa0L, acc_hm_fullmem hm0,
        hok0, fun val _ => by dsimp only [stkInit]; rw [hev0 val]⟩)
    (fun J (aB, spB, bB, ()) ml ⟨hspLe, haccGe0, haccLeCap, sW, aW, tm0, tm1, tm2, tm3, q0, q1,
      q2, hstkL, hsoaL, hmL, hsOk, hinv⟩ ih => ?_)
  have hrF : ∀ (stk' soa' : List (BitVec 64)) (tm0' tm1' tm2' tm3' q0' q1' q2' : BitVec 64)
    (m' : Mem 64), stk'.length = 64 → soa'.length = 3 * cB.toNat →
    FullMem stk' tm0' tm1' tm2' tm3' q0' q1' q2' soa' m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m' :=
    fun stk' soa' tm0' tm1' tm2' tm3' q0' q1' q2' m' hsL hsoa' hm' =>
      hQ 0xFFFFFFFFFFFFFFFF#64 tm0' tm1' tm2' tm3' soa' m' hsoa' (acc_uncarve_all stk' soa' tm0'
        tm1' tm2' tm3' q0' q1' q2' m' hsL hm') (fun h => absurd rfl h)
  have hrFL : Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
    hrF sW aW tm0 tm1 tm2 tm3 q0 q1 q2 ml hstkL hsoaL hmL
  c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
    (fun _ _ m' hm' => by
      subst m'; (try dsimp only [Blocks.get]); c0_hstraight; wjz0 hrFL (fun hsp0B => ?_)
      have hsp0 : spB.toNat = 0 := by
        have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hsp0B; exact hsp0B); rw [h]; rfl
      have hmTmpL := acc_hm_tmp1 hmL
      c0s; refine bvp_wp_st64 (sp0 + 768#64) 3 (by simp) hmTmpL (by dsimp [Arg.val]; rfl) fun m1 hm1
        => ?_
      change (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, aB] ⋆ _) m1 at hm1; c0fg
      refine hQ aB tm0 tm1 tm2 aB aW m1 hsoaL (acc_uncarve_all sW aW tm0 tm1 tm2 aB q0 q1 q2 m1
        hstkL (acc_hm_end hm1)) fun _ =>
        ⟨rfl, haccGe0, haccLeCap, fun val hHom => ?_⟩
      have h1 := hinv val hHom; rw [hsp0] at h1
      simpa only [sTriples, evAccSum, List.range_zero, List.map_nil, List.foldl_nil,
        BitVec.add_zero] using h1)
    (fun Jexit hJexit => ?_)
  refine wp_jnz_split' (fun hspPosB => ?_) (fun _ => by c0fg; exact hJexit () ml rfl)
  c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0fg; exact hJexit () ml rfl)
  let sp1 := spB - 1#64; obtain ⟨hspPos, hbudPos, hsp1Nat, hbud1⟩ := pop_sp
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hspPosB; exact hspPosB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbudPosB; exact hbudPosB)
  change sp1.toNat = spB.toNat - 1 at hsp1Nat
  have ⟨hsh0, hsh1, hsh2, hsh3⟩ := acc_shl1 (sp1 := sp1) (by omega)
  have hmStkL := acc_hm_stkl hmL
  c0s; refine wp_ld64 sp0 (2 * sp1.toNat) (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) ?_
  c0s; refine wp_ld64 sp0 (2 * sp1.toNat + 1) (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) ?_
  let pk := sW.getD (2 * sp1.toNat) 0#64; let scBv := sW.getD (2 * sp1.toNat + 1) 0#64
  let t1 := BitVec.setWidth 32 (pk &&& 0xFFFFFFFF#64)
  let t2 := BitVec.setWidth 32 (pk >>> (32 : Nat))
  obtain ⟨hg0, hg1, ht1Lt, ht1S, ht2Ok, hiS⟩ := acc_pop htotN32 hspLe hspPos hsp1Nat hsOk hinv
    (by omega) (by omega)
  rw [hg0, hg1]
  c0_hstraight
  refine acc_wp_var_loop hAux32 t1 hnv16' hvmB' hvmP hcF (acc_hm_cl hmL) (fun _ => ?_)
  obtain ⟨nr1, hnr1⟩ := bvp_nodeRec?_of_lt ht1Lt
  have hnb1 := nodeRec_bounds_of_rawDagCtx hctx ht1Lt hnr1; dsimp only at hnb1
  rcases hnb1 with ⟨_, _, _, _, ha0Eq1, ha1Eq1, _, hopEq1, harEq1, _, _, _, _, _, _, _, _⟩
  have hchSorts1 := bvp_ch_sorts hctx ht1Lt hnr1
  have hmBL := acc_hm_bl hmL
  c0call hAddr; refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact ht1Lt, hmBL, ?_⟩
  obtain ⟨Rnode1, hmN1⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact ht1Lt) hmBL
  let raw1 := rawNodeRec in0 cert t1.toNat
  change (bytes (rawNodeAddr iP cP in0 cert t1.toNat) raw1.toBytes ⋆ Rnode1) ml at hmN1
  dsimp only; c0s
  refine wp_load_bytes_off 8 rfl (by decide) hmN1 (congrArg (_ + ·) rfl) rlen rlen
    raw1.slice_op_ar ?_
  c0s; refine wp_load_bytes_off 8 rfl (by decide) hmN1 (congrArg (_ + ·) rfl) rlen rlen
    raw1.slice_op_ar ?_
  c0_hstraight; c0_hstep_nobound
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_)
    (fun JnotAdd hJnotAdd => ?_)
  · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; c0s
    refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_)
      (fun JnotSub hJnotSub => ?_)
    · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; c0s
      refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_)
        (fun JnotNeg hJnotNeg => ?_)
      · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; c0_hstraight
        refine wp_jnz_split' (fun ht2NoneB => ?_) (fun ht2NeB => ?_)
        · have ht2None : t2.toNat = noneId.toNat := by
            have h := beq_iff_eq.mp (by dsimp [Arg.val] at ht2NoneB; exact ht2NoneB)
            exact (congrArg BitVec.toNat h).trans rfl
          c0_hstep_nobound; c0_hstraight
          refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
            (fun _ _ m' hm' => ?_) (fun JnotMul hJnotMul => ?_)
          · subst m'; (try dsimp only [Blocks.get]); c0_hstraight; wjz0f hrFL (fun haccLtB => ?_)
            have haLt : aB.toNat < cB.toNat := acc_not_ule haccLtB
            refine acc_wp_leaf1 hMonom hctx hstEq hw hvmP hvmO' ht1Lt ht1S hstkMulFit houtFit
              hc30' haLt hstkL hsoaL hmL hrF (fun cM m0M m1M m2 hm2 hmonEv => ?_)
            c0f; have hacc1 : (aB + 1#64).toNat = aB.toNat + 1 := inc_nat (by omega)
            refine ih (aB + 1#64, sp1, bB - 1#64, ()) m2 hbud1
              ⟨by omega, by rw [hacc1]; omega, by rw [hacc1]; omega, sW, _, cM, m0M, m1M, tm3, q0,
                q1, q2, hstkL, by simp [hsoaL], hm2, fun i hi => hsOk i (by omega),
                fun val hHom => ?_⟩
            dsimp only; rw [hacc1]; have hiS' := hiS val hHom; rw [ht2None, accFac_none] at hiS'
            exact acc_leaf hw haLt hsoaL (hmonEv val hHom) hiS'
          · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotMul () ml rfl)
            c0_hstraight
            refine wp_jnz_split' (fun har2B => ?_) (fun _ => by c0fg; exact hJnotMul () ml rfl)
            c0_hstraight
            refine wp_jnz_split' (fun hopMulB => ?_) (fun _ => by c0fg; exact hJnotMul () ml rfl)
            obtain ⟨har2, hopMul⟩ := bvp_dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq1 hopEq1
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopMulB
                  exact hopMulB)
            rcases hchSorts1.2 w ht1S har2 (Or.inr (Or.inr hopMul)) with ⟨h0N, h1N, h0S, h1S⟩
            c0_hstraight; wjz0f hrFL fun hb => ?_
            have hspLt32 : sp1.toNat < 32 := by
              have h : ¬ 32 ≤ sp1.toNat := by
                dsimp [Arg.val] at hb; simpa [BitVec.ule, sp1] using hb
              omega
            c0s; refine wp_load_bytes_zero rfl (by decide) hmN1 rfl rlen rlen raw1.slice_a0 ?_
            rw [ha0Eq1]
            c0s; refine wp_load_bytes_off 4 rfl (by decide) hmN1 rfl rlen rlen raw1.slice_a1 ?_
            rw [ha1Eq1]
            c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
              (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
            c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
              (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1 hm1 => ?_
            c0f; have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := inc_nat (by omega)
            let pk' := packTids nr1.a0.toBitVec nr1.a1.toBitVec
            let stk' := (sW.set (2 * sp1.toNat) pk').set (2 * sp1.toNat + 1) scBv
            change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
            have ha1Ne : nr1.a1.toNat ≠ noneId.toNat := by
              have := Nat.lt_trans h1N ht1Lt; omega
            obtain ⟨hokN, hevStk⟩ := acc_push1 (d := d) (sc1 := scBv) hspLt32 hstkL
              ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ (Or.inr ⟨Nat.lt_trans h1N ht1Lt, h1S⟩)
              (fun i hi => hsOk i (by omega))
            refine ih (aB, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
              ⟨by rw [hsp1_1]; omega, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0, q1,
                q2, by simp [stk', hstkL], hsoaL, acc_hm_fullmem hm1,
                by rw [hsp1_1]; exact hokN, fun val hHom => ?_⟩
            dsimp only; have hev := (hHom.2 t1.toNat ht1Lt nr1 hnr1 ht1S).2.2.2.1 har2 hopMul
            have heq := hiS val hHom; dsimp only at heq
            rw [ht2None, accFac_none, BitVec.mul_one, hev, ← BitVec.mul_assoc] at heq
            rw [hsp1_1]; dsimp only [stk', pk', scBv, t2] at heq hevStk ⊢
            rw [hevStk val]; simp only [UInt32.toNat_toBitVec, accFac_ne val ha1Ne, ← heq]
        · have ht2Ne : t2.toNat ≠ noneId.toNat := by
            have h := beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at ht2NeB; exact ht2NeB)
            intro hEq; exact h (BitVec.eq_of_toNat_eq hEq)
          rcases ht2Ok with ht2Bad | ⟨ht2Lt, ht2S⟩
          · exact absurd ht2Bad ht2Ne
          c0_hstraight
          refine acc_wp_var_loop hAux32 t2 hnv16' hvmB' hvmP hcF (acc_hm_cl hmL) (fun _ => ?_)
          · obtain ⟨nr2, hnr2⟩ := bvp_nodeRec?_of_lt ht2Lt
            have hnb2 := nodeRec_bounds_of_rawDagCtx hctx ht2Lt hnr2; dsimp only at hnb2
            rcases hnb2 with ⟨_, _, _, _, ha0Eq2, ha1Eq2, _, hopEq2, harEq2, _, _, _, _, _, _, _,
              _⟩
            have hchSorts2 := bvp_ch_sorts hctx ht2Lt hnr2
            c0call hAddr; refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact ht2Lt, hmBL, ?_⟩
            obtain ⟨Rnode2, hmN2⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact ht2Lt) hmBL
            let raw2 := rawNodeRec in0 cert t2.toNat
            change (bytes (rawNodeAddr iP cP in0 cert t2.toNat) raw2.toBytes ⋆ Rnode2) ml at hmN2
            dsimp only; c0s
            refine wp_load_bytes_off 8 rfl (by decide) hmN2 (congrArg (_ + ·) rfl) rlen rlen
              raw2.slice_op_ar ?_
            c0s; refine wp_load_bytes_off 8 rfl (by decide) hmN2 (congrArg (_ + ·) rfl) rlen rlen
              raw2.slice_op_ar ?_
            c0_hstraight; c0_hstep_nobound
            refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
              (fun _ _ m' hm' => ?_) (fun JnotAdd2 hJnotAdd2 => ?_)
            · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; c0s
              refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
                (fun _ _ m' hm' => ?_) (fun JnotSub2 hJnotSub2 => ?_)
              · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; c0s
                refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
                  (fun _ _ m' hm' => ?_) (fun JnotNeg2 hJnotNeg2 => ?_)
                · subst m'; (try dsimp only [Blocks.get]); c0_hstraight
                  wjz0f hrFL (fun haccLtB => ?_)
                  have haLt : aB.toNat < cB.toNat := acc_not_ule haccLtB
                  refine acc_wp_leaf2 hMonom hctx hstEq hw hvmP hvmO' ht1Lt ht1S ht2Lt ht2S
                    hstkMulFit houtFit hout2Fit hc30' haLt hstkL hsoaL hmL hrF
                    (fun c1 l0 l1 c2 r0 r1 m3 hm3 hm1V hm2V hm1Ev hm2Ev => ?_)
                  c0f; have hacc1 : (aB + 1#64).toNat = aB.toNat + 1 := inc_nat (by omega)
                  refine ih (aB + 1#64, sp1, bB - 1#64, ()) m3 hbud1
                    ⟨by omega, by rw [hacc1]; omega, by rw [hacc1]; omega, sW, _, c2, r0, r1, tm3,
                      c1, l0, l1, hstkL, by simp [hsoaL], hm3, fun i hi => hsOk i (by omega),
                      fun val hHom => ?_⟩
                  dsimp only; rw [hacc1]; have hiS' := hiS val hHom
                  rw [accFac_ne val ht2Ne] at hiS'
                  exact acc_leaf2 hw haLt hsoaL hm1V hm2V (hm1Ev val hHom) (hm2Ev val hHom) hiS'
                · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotNeg2 () ml rfl)
                  c0_hstraight
                  refine wp_jnz_split' (fun har1B => ?_)
                    (fun _ => by c0fg; exact hJnotNeg2 () ml rfl)
                  c0_hstraight
                  refine wp_jnz_split' (fun hopNegB => ?_)
                    (fun _ => by c0fg; exact hJnotNeg2 () ml rfl)
                  obtain ⟨har1, hopNeg⟩ := bvp_dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq2
                    hopEq2 (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B
                               exact har1B)
                    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB
                        exact hopNegB)
                  rcases hchSorts2.1 w ht2S har1 hopNeg with ⟨h0N, h0S⟩
                  c0_hstraight; wjz0f hrFL fun hb => ?_
                  have hspLt32 : sp1.toNat < 32 := by
                    have h : ¬ 32 ≤ sp1.toNat := by
                      dsimp [Arg.val, sp1] at hb ⊢; simpa [BitVec.ule] using hb
                    omega
                  c0s; refine wp_load_bytes_zero rfl (by decide) hmN2 rfl rlen rlen raw2.slice_a0
                    ?_
                  rw [ha0Eq2]
                  c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
                    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
                  c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
                    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1 hm1 => ?_
                  c0f; have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := inc_nat (by omega)
                  let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
                  let stk' := (sW.set (2 * sp1.toNat) (packTids t1 nr2.a0.toBitVec)).set
                    (2 * sp1.toNat + 1) scNeg
                  change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
                  have ha0Ne : nr2.a0.toNat ≠ noneId.toNat := by
                    have := Nat.lt_trans h0N ht2Lt; omega
                  obtain ⟨hokN, hevStk⟩ := acc_push1 (d := d) (sc1 := scNeg) hspLt32 hstkL
                    ⟨ht1Lt, ht1S⟩ (Or.inr ⟨Nat.lt_trans h0N ht2Lt, h0S⟩)
                    (fun i hi => hsOk i (by omega))
                  refine ih (aB, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
                    ⟨by rw [hsp1_1]; omega, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0,
                      q1, q2, by simp [stk', hstkL], hsoaL, acc_hm_fullmem hm1,
                      by rw [hsp1_1]; exact hokN, fun val hHom => ?_⟩
                  dsimp only; have hev := ((hHom.2 t2.toNat ht2Lt nr2 hnr2 ht2S).1 har1 hopNeg)
                  have heq := hiS val hHom; dsimp only at heq
                  rw [accFac_ne val ht2Ne, hev, BitVec.mul_neg] at heq
                  rw [hsp1_1]; dsimp only [stk', scNeg, scBv, t1, pk] at heq hevStk ⊢
                  rw [hevStk val]; simp only [UInt32.toNat_toBitVec, accFac_ne val ha0Ne,
                    scNeg_mul hw, BitVec.neg_mul, BitVec.mul_neg, ← heq]
              · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotSub2 () ml rfl)
                c0_hstraight
                refine wp_jnz_split' (fun har2B => ?_)
                  (fun _ => by c0fg; exact hJnotSub2 () ml rfl)
                c0_hstraight
                refine wp_jnz_split' (fun hopSubB => ?_)
                  (fun _ => by c0fg; exact hJnotSub2 () ml rfl)
                obtain ⟨har2, hSb⟩ := bvp_dec_ar_op .inline2 NodeOp.bvsub.toUInt16 harEq2 hopEq2
                  (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B
                      exact har2B)
                  (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopSubB
                      exact hopSubB)
                rcases hchSorts2.2 w ht2S har2 (Or.inr (Or.inl hSb)) with ⟨h0N, h1N, h0S, h1S⟩
                c0_hstraight; wjz0f hrFL (fun hsp2B => ?_)
                have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 :=
                  bv64_add_toNat (by rw [show (2#64).toNat = 2 from rfl]; omega)
                have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ acc_not_ult hsp2B
                refine acc_wp_push2R true hsp2Le hstkL hdag (by rw [hnbE]; exact ht2Lt)
                  ha0Eq2 ha1Eq2 hmN2 hmL fun m1 hm1 => ?_
                c0f; let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
                let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 nr2.a0.toBitVec)).set
                  (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2)
                  (packTids t1 nr2.a1.toBitVec)).set (2 * sp1.toNat + 3) scNeg
                have ha0Ne : nr2.a0.toNat ≠ noneId.toNat := by
                  have := Nat.lt_trans h0N ht2Lt; omega
                have ha1Ne : nr2.a1.toNat ≠ noneId.toNat := by
                  have := Nat.lt_trans h1N ht2Lt; omega
                obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scNeg) hsp2Le
                  hstkL ⟨ht1Lt, ht1S⟩ (Or.inr ⟨Nat.lt_trans h0N ht2Lt, h0S⟩) ⟨ht1Lt, ht1S⟩
                  (Or.inr ⟨Nat.lt_trans h1N ht2Lt, h1S⟩) (fun i hi => hsOk i (by omega))
                refine ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1
                  ⟨hsp2Nat ▸ hsp2Le, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0, q1,
                    q2, by simp [stk', hstkL], hsoaL, hm1, by rw [hsp2Nat]; exact hokN,
                    fun val hHom => ?_⟩
                dsimp only; have hev := (hHom.2 t2.toNat ht2Lt nr2 hnr2 ht2S).2.2.1 har2 hSb
                have heq := hiS val hHom; dsimp only at heq
                rw [accFac_ne val ht2Ne, hev, BitVec.sub_eq_add_neg, BitVec.mul_add] at heq
                rw [hsp2Nat]; dsimp only [stk', scNeg, scBv, t1, pk] at heq hevStk ⊢
                rw [hevStk val]
                simp only [UInt32.toNat_toBitVec, accFac_ne val ha0Ne, accFac_ne val ha1Ne,
                  scNeg_mul hw, BitVec.neg_mul, BitVec.mul_neg, ← heq]
            · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotAdd2 () ml rfl)
              c0_hstraight
              refine wp_jnz_split' (fun har2B => ?_)
                (fun _ => by c0fg; exact hJnotAdd2 () ml rfl)
              c0_hstraight
              refine wp_jnz_split' (fun hopAddB => ?_)
                (fun _ => by c0fg; exact hJnotAdd2 () ml rfl)
              obtain ⟨har2, hopAdd⟩ := bvp_dec_ar_op .inline2 NodeOp.bvadd.toUInt16 harEq2 hopEq2
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B
                    exact har2B)
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopAddB
                    exact hopAddB)
              rcases hchSorts2.2 w ht2S har2 (Or.inl hopAdd) with ⟨h0N, h1N, h0S, h1S⟩
              c0_hstraight; wjz0f hrFL (fun hsp2B => ?_)
              have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 :=
                bv64_add_toNat (by rw [show (2#64).toNat = 2 from rfl]; omega)
              have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ acc_not_ult hsp2B
              refine acc_wp_push2R false hsp2Le hstkL hdag (by rw [hnbE]; exact ht2Lt)
                ha0Eq2 ha1Eq2 hmN2 hmL fun m1 hm1 => ?_
              c0f
              let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 nr2.a0.toBitVec)).set
                (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2)
                (packTids t1 nr2.a1.toBitVec)).set (2 * sp1.toNat + 3) scBv
              have ha0Ne : nr2.a0.toNat ≠ noneId.toNat := by
                have := Nat.lt_trans h0N ht2Lt; omega
              have ha1Ne : nr2.a1.toNat ≠ noneId.toNat := by
                have := Nat.lt_trans h1N ht2Lt; omega
              obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scBv) hsp2Le
                hstkL ⟨ht1Lt, ht1S⟩ (Or.inr ⟨Nat.lt_trans h0N ht2Lt, h0S⟩) ⟨ht1Lt, ht1S⟩
                (Or.inr ⟨Nat.lt_trans h1N ht2Lt, h1S⟩) (fun i hi => hsOk i (by omega))
              refine ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1
                ⟨hsp2Nat ▸ hsp2Le, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0, q1,
                  q2, by simp [stk', hstkL], hsoaL, hm1, by rw [hsp2Nat]; exact hokN,
                  fun val hHom => ?_⟩
              dsimp only; have hev := (hHom.2 t2.toNat ht2Lt nr2 hnr2 ht2S).2.1 har2 hopAdd
              have heq := hiS val hHom; dsimp only at heq
              rw [accFac_ne val ht2Ne, hev, BitVec.mul_add] at heq
              rw [hsp2Nat]; dsimp only [stk', scBv, t1, pk] at heq hevStk ⊢
              rw [hevStk val]
              simp only [UInt32.toNat_toBitVec, accFac_ne val ha0Ne, accFac_ne val ha1Ne, ← heq]
      · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
        c0_hstraight
        refine wp_jnz_split' (fun har1B => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
        c0_hstraight
        refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
        obtain ⟨har1, hopNeg⟩ := bvp_dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq1 hopEq1
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B; exact har1B)
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB; exact hopNegB)
        rcases hchSorts1.1 w ht1S har1 hopNeg with ⟨h0N, h0S⟩
        c0_hstraight; wjz0f hrFL fun hb => ?_
        have hspLt32 : sp1.toNat < 32 := by
          have h : ¬ 32 ≤ sp1.toNat := by dsimp [Arg.val] at hb; simpa [BitVec.ule, sp1] using hb
          omega
        c0s; refine wp_load_bytes_zero rfl (by decide) hmN1 rfl rlen rlen raw1.slice_a0 ?_
        rw [ha0Eq1]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
          (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
        c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
          (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1 hm1 => ?_
        c0f; have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := inc_nat (by omega)
        let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
        let stk' := (sW.set (2 * sp1.toNat) (packTids nr1.a0.toBitVec t2)).set
          (2 * sp1.toNat + 1) scNeg
        change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
        obtain ⟨hokN, hevStk⟩ := acc_push1 (d := d) (sc1 := scNeg) hspLt32 hstkL
          ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ ht2Ok (fun i hi => hsOk i (by omega))
        refine ih (aB, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
          ⟨by rw [hsp1_1]; omega, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0, q1, q2,
            by simp [stk', hstkL], hsoaL, acc_hm_fullmem hm1,
            by rw [hsp1_1]; exact hokN, fun val hHom => ?_⟩
        dsimp only; have hev := ((hHom.2 t1.toNat ht1Lt nr1 hnr1 ht1S).1 har1 hopNeg)
        have heq := hiS val hHom; dsimp only at heq; rw [hev] at heq
        rw [hsp1_1]; dsimp only [stk', scNeg, scBv, t2, pk] at heq hevStk ⊢
        rw [hevStk val]; simp only [UInt32.toNat_toBitVec, scNeg_mul hw, ← heq]
    · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotSub () ml rfl)
      c0_hstraight
      refine wp_jnz_split' (fun har2B => ?_) (fun _ => by c0fg; exact hJnotSub () ml rfl)
      c0_hstraight
      refine wp_jnz_split' (fun hopSubB => ?_) (fun _ => by c0fg; exact hJnotSub () ml rfl)
      obtain ⟨har2, hSb⟩ := bvp_dec_ar_op .inline2 NodeOp.bvsub.toUInt16 harEq1 hopEq1
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopSubB; exact hopSubB)
      rcases hchSorts1.2 w ht1S har2 (Or.inr (Or.inl hSb)) with ⟨h0N, h1N, h0S, h1S⟩
      c0_hstraight; wjz0f hrFL (fun hsp2B => ?_)
      have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 :=
        bv64_add_toNat (by rw [show (2#64).toNat = 2 from rfl]; omega)
      have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ acc_not_ult hsp2B
      refine acc_wp_push2L true hsp2Le hstkL hdag (by rw [hnbE]; exact ht1Lt)
        ha0Eq1 ha1Eq1 hmN1 hmL fun m1 hm1 => ?_
      c0f; let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
      let stk' := (((sW.set (2 * sp1.toNat) (packTids nr1.a0.toBitVec t2)).set
        (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2) (packTids nr1.a1.toBitVec t2)).set
        (2 * sp1.toNat + 3) scNeg
      obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scNeg) hsp2Le hstkL
        ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ ht2Ok ⟨Nat.lt_trans h1N ht1Lt, h1S⟩ ht2Ok
        (fun i hi => hsOk i (by omega))
      refine ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1
        ⟨hsp2Nat ▸ hsp2Le, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0, q1, q2,
          by simp [stk', hstkL], hsoaL, hm1, by rw [hsp2Nat]; exact hokN, fun val hHom => ?_⟩
      dsimp only; have hev := (hHom.2 t1.toNat ht1Lt nr1 hnr1 ht1S).2.2.1 har2 hSb
      have heq := hiS val hHom; dsimp only at heq ⊢
      rw [hev, BitVec.sub_eq_add_neg, BitVec.mul_add, BitVec.add_mul] at heq
      rw [hsp2Nat]; dsimp only [stk', scNeg, scBv, t2, pk] at heq hevStk ⊢
      rw [hevStk val]
      simp only [UInt32.toNat_toBitVec, scNeg_mul hw, BitVec.neg_mul, BitVec.mul_neg, ← heq]
  · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
    c0_hstraight
    refine wp_jnz_split' (fun har2B => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
    c0_hstraight
    refine wp_jnz_split' (fun hopAddB => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
    obtain ⟨har2, hopAdd⟩ := bvp_dec_ar_op .inline2 NodeOp.bvadd.toUInt16 harEq1 hopEq1
      (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
      (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopAddB; exact hopAddB)
    rcases hchSorts1.2 w ht1S har2 (Or.inl hopAdd) with ⟨h0N, h1N, h0S, h1S⟩
    c0_hstraight; wjz0f hrFL (fun hsp2B => ?_)
    have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 :=
      bv64_add_toNat (by rw [show (2#64).toNat = 2 from rfl]; omega)
    have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ acc_not_ult hsp2B
    refine acc_wp_push2L false hsp2Le hstkL hdag (by rw [hnbE]; exact ht1Lt)
      ha0Eq1 ha1Eq1 hmN1 hmL fun m1 hm1 => ?_
    c0f
    let stk' := (((sW.set (2 * sp1.toNat) (packTids nr1.a0.toBitVec t2)).set
      (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2) (packTids nr1.a1.toBitVec t2)).set
      (2 * sp1.toNat + 3) scBv
    obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scBv) hsp2Le hstkL
      ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ ht2Ok ⟨Nat.lt_trans h1N ht1Lt, h1S⟩ ht2Ok
      (fun i hi => hsOk i (by omega))
    refine ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1
      ⟨hsp2Nat ▸ hsp2Le, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0, q1, q2,
        by simp [stk', hstkL], hsoaL, hm1, by rw [hsp2Nat]; exact hokN, fun val hHom => ?_⟩
    dsimp only; have hev := (hHom.2 t1.toNat ht1Lt nr1 hnr1 ht1S).2.1 har2 hopAdd
    have heq := hiS val hHom; dsimp only at heq ⊢
    rw [hev, BitVec.mul_add, BitVec.add_mul] at heq
    rw [hsp2Nat]; dsimp only [stk', scBv, t2, pk] at heq hevStk ⊢
    rw [hevStk val]; simp only [UInt32.toNat_toBitVec, ← heq]
#assert_std3 cpc_bv_neg_poly_acc_wp
#assert_std3 cpc_bv_read_monom_wp
#assert_std3 cpc_bv_accum_expr_wp
#assert_std3 cpc_bv_check_poly_match_wp
#assert_std3 cpc_bv_check_diff_eq_wp
#assert_std3 cpc_bv_check_sop_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
