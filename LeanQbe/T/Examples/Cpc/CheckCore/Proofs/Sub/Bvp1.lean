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
private theorem acc_uncarve {sp0 : BitVec 64} {sW : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem
    64} (hlen : sW.length = 64) (hm : (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256 ⋆ R) m) :
    (region sp0 768 ⋆ R) m := by
  have ha : (array64 sp0 sW ⋆ (region (sp0 + 512#64) 256 ⋆ R)) m := by
    rw [bvp_arr64_eq]; exact sep_cast hm (by ac_rfl)
  have hb := sep_mono (fun _ h => array64_to_region_len hlen (by decide) h) ha
  change (region sp0 512 ⋆ _) m at hb
  have hc : ((region sp0 512 ⋆ region (sp0 + 512#64) 256) ⋆ R) m := sep_cast hb (by ac_rfl)
  rwa [region_merge_of_sum rfl (show 512 + 256 = 768 from rfl) (by decide)] at hc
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
private theorem acc_push1 {d : DagView} {w sp : Nat} {a0 : UInt32} {sc1 : BitVec 64} {sW : List
    (BitVec 64)} (hsp : sp < 32) (hstkL : sW.length = 64) (ha0Lt : a0.toNat < d.nNodes) (h0S :
    d.nodeSortExt a0.toNat = .bv w) (hsOk : ∀ i < sp, (sW.getD (2 * i) 0#64).toNat < d.nNodes ∧
    d.nodeSortExt (sW.getD (2 * i) 0#64).toNat = .bv w) :
    let stk' := (sW.set (2 * sp) (BitVec.setWidth 64 a0.toBitVec)).set (2 * sp + 1) sc1
(∀ i < sp + 1, (stk'.getD (2 * i) 0#64).toNat < d.nNodes ∧ d.nodeSortExt (stk'.getD (2 * i)
    0#64).toNat = .bv w) ∧ ∀ val : Nat → BitVec w, evSum val (sPairs stk' (sp + 1)) = evSum val
    (sPairs sW sp) + sc1.truncate w * val a0.toNat := by
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi0 : i = sp
    · subst hi0; rw [getD_set_ne (by omega), getD_set_eq (by omega), bv32_setWidth64_toNat]
      exact ⟨ha0Lt, h0S⟩
    · rw [getD_set_ne (by omega), getD_set_ne (by omega)]; exact hsOk i (by
        omega)
  · rw [sPairs_succ, evSum_snoc]; dsimp [stk']
    rw [sPairs_congr _ sp (2 * sp + 1) _ (by omega), sPairs_congr _ sp (2 * sp) _ (by omega),
      getD_set_eq (by simp [hstkL]; omega), getD_set_ne (by omega), getD_set_eq (by omega),
      bv32_setWidth64_toNat]
    rfl
private theorem acc_push2 {d : DagView} {w sp : Nat} {a0 a1 : UInt32}
    {sc0 sc1 : BitVec 64} {sW : List (BitVec 64)} (hsp2 : sp + 2 ≤ 32)
    (hstkL : sW.length = 64)
    (ha0Lt : a0.toNat < d.nNodes) (ha1Lt : a1.toNat < d.nNodes)
    (h0S : d.nodeSortExt a0.toNat = .bv w) (h1S : d.nodeSortExt a1.toNat = .bv w)
    (hsOk : ∀ i < sp, (sW.getD (2 * i) 0#64).toNat < d.nNodes ∧ d.nodeSortExt (sW.getD (2 * i)
      0#64).toNat = .bv w) :
    let stk' := (((sW.set (2 * sp) (BitVec.setWidth 64 a0.toBitVec)).set
      (2 * sp + 1) sc0).set (2 * sp + 2) (BitVec.setWidth 64 a1.toBitVec)).set (2 * sp + 3) sc1
    (∀ i < sp + 2, (stk'.getD (2 * i) 0#64).toNat < d.nNodes ∧ d.nodeSortExt (stk'.getD (2 * i)
      0#64).toNat = .bv w) ∧
    ∀ val : Nat → BitVec w, evSum val (sPairs stk' (sp + 2)) = evSum val (sPairs sW sp) +
      (sc0.truncate w * val a0.toNat + sc1.truncate w * val a1.toNat) := by
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi1 : i = sp + 1
    · subst hi1; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        getD_set_ne (by omega), getD_set_eq (by simp [hstkL]; omega),
        bv32_setWidth64_toNat]
      exact ⟨ha1Lt, h1S⟩
    · rw [getD_set_ne (by omega), getD_set_ne (by omega)]; by_cases hi0 : i = sp
      · subst hi0; rw [getD_set_ne (by omega), getD_set_eq (by omega), bv32_setWidth64_toNat]
        exact ⟨ha0Lt, h0S⟩
      · rw [getD_set_ne (by omega), getD_set_ne (by omega)]; exact hsOk i (by omega)
  · rw [sPairs_succ, sPairs_succ, evSum_snoc, evSum_snoc]
    have hpre : sPairs stk' sp = sPairs sW sp := by
      dsimp [stk']; rw [sPairs_congr _ _ _ _ (by omega), sPairs_congr _ _ _ _ (by omega),
        sPairs_congr _ _ _ _ (by omega), sPairs_congr _ _ _ _ (by omega)]
    have hg0 : stk'.getD (2 * sp) 0#64 = BitVec.setWidth 64 a0.toBitVec := by
      dsimp [stk']; rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
        getD_set_eq (by omega)]
    have hg1 : stk'.getD (2 * sp + 1) 0#64 = sc0 := by
      dsimp [stk']; rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq
        (by simp [hstkL]; omega)]
    have hg2 : stk'.getD (2 * (sp + 1)) 0#64 = BitVec.setWidth 64 a1.toBitVec := by
      dsimp [stk']; rw [show 2 * (sp + 1) = 2 * sp + 2 by omega,
        getD_set_ne (by omega), getD_set_eq (by simp [hstkL]; omega)]
    have hg3 : stk'.getD (2 * (sp + 1) + 1) 0#64 = sc1 := by
      dsimp [stk']; rw [show 2 * (sp + 1) + 1 = 2 * sp + 3 by omega,
        getD_set_eq (by simp [hstkL]; omega)]
    rw [hpre, hg0, hg1, hg2, hg3, bv32_setWidth64_toNat, bv32_setWidth64_toNat]
    change _ + sc0.truncate w * val a0.toNat + sc1.truncate w * val a1.toNat = _; ac_rfl
private theorem acc_carve0 {sp0 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hsF :
    sp0.toNat + 1024 + 24 * cap < 2 ^ 64) (hm : (region sp0 768 ⋆ R) m) : (sp0 + 512#64).toNat + 256
    < 2 ^ 64 ∧ (sp0 + 768#64).toNat + 24 < 2 ^ 64 ∧ ∃ stk0 : List (BitVec 64), stk0.length = 64 ∧
    (array (t := i64) sp0 stk0 ⋆ region (sp0 + 512#64) 256 ⋆ R) m := by
  have h1 : (sp0 + 512#64).toNat + 256 < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (512#64).toNat = 512 from rfl]; omega), show (512#64).toNat =
      512 from rfl]; omega
  have h2 : (sp0 + 768#64).toNat + 24 < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (768#64).toNat = 768 from rfl]; omega), show (768#64).toNat =
      768 from rfl]; omega
  obtain ⟨stk0, hstk0L, hmCarv⟩ := region_carve_array64_frame (cnt := 64) (by decide) (by omega) hm
  rw [bvp_arr64_eq, show BitVec.ofNat 64 (8 * 64) = 512#64 from rfl,
    show 768 - 8 * 64 = 256 from rfl] at hmCarv
  exact ⟨h1, h2, stk0, hstk0L, sep_cast hmCarv (by ac_rfl)⟩
private theorem acc_uncarve_all {iP cP wP sp0 : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {F : Mem 64 → Prop} (sW aW : List (BitVec 64)) (tm0 tm1 tm2 tm3 : BitVec 64) (m' : Mem 64) (hL :
    sW.length = 64) (hm' : (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆
    bytes cP cert ⋆ bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆
    region (sp0 + 800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆ F) m') : (bytes iP in0 ⋆ bytes
    cP cert ⋆ bytes wP st.toBytes ⋆ region sp0 768 ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2,
    tm3] ⋆ region (sp0 + 800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆ F) m' := by
  have h1 := acc_uncarve (sp0 := sp0) hL (m := m') (R := bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP
    st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ region (sp0 + 800#64) 224 ⋆
    array (t := i64) (sp0 + 1024#64) aW ⋆ F) (sep_cast hm' (by ac_rfl))
  exact sep_cast h1 (by ac_rfl)
private theorem acc_init {d : DagView} {w : Nat} {rT : BitVec 32} {sign : BitVec 64} {stk0 : List
    (BitVec 64)} (hstk0L : stk0.length = 64) (hrLt : rT.toNat < d.nNodes) (hrS : d.nodeSortExt
    rT.toNat = .bv w) :
    let stkInit := (stk0.set 0 (BitVec.setWidth 64 rT)).set 1 sign
(∀ i < (1#64 : BitVec 64).toNat, (stkInit.getD (2 * i) 0#64).toNat < d.nNodes ∧ d.nodeSortExt
    (stkInit.getD (2 * i) 0#64).toNat = .bv w) ∧ ∀ val : Nat → BitVec w, evSum val (sPairs stkInit
    (1#64 : BitVec 64).toNat) = sign.truncate w * val rT.toNat := by
  intro stkInit; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · obtain rfl : i = 0 := by change i < 1 at hi; omega
    dsimp only [stkInit]
    rw [Nat.mul_zero, getD_set_ne (by decide), getD_set_eq (by omega), bv32_setWidth64_toNat]; exact
      ⟨hrLt, hrS⟩
  · dsimp only [stkInit]; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, sPairs_succ]
    change evSum val ([] ++ _) = _; rw [List.nil_append]; unfold evSum
    rw [List.foldl_cons, List.foldl_nil, BitVec.zero_add, Nat.mul_zero, getD_set_ne (by decide),
      getD_set_eq (by omega), getD_set_eq (by simp [hstk0L]), bv32_setWidth64_toNat]
private theorem acc_leaf {w cap acc : Nat} {env : Nat → BitVec w} {aW : List (BitVec 64)} {scBv cM
    m0M m1M : BitVec 64} {vt goalRhs sumRest : BitVec w} (hw : ValidWidth w) (haccLt : acc < cap)
    (hsoaL : aW.length = 3 * cap) (hmEv : evalTerm env ⟨cM, m0M, m1M⟩ = vt) (hsplit : evalPoly env
    (termsSlice aW cap 0 acc) + (sumRest + scBv.truncate w * vt) = goalRhs) : evalPoly env
    (termsSlice (((aW.set acc (scBv * cM)).set (cap + acc) m0M).set (2 * cap + acc) m1M) cap 0 (acc
    + 1)) + sumRest = goalRhs := by
  rw [ts_wr_snoc aW cap acc (scBv * cM) m0M m1M haccLt (by omega), evalPoly_snoc]
  have ht : evalTerm env ⟨scBv * cM, m0M, m1M⟩ = scBv.truncate w * vt := by
    rw [← hmEv]; unfold evalTerm; dsimp only
    rw [truncate_mul (validWidth_le64 hw), BitVec.mul_assoc]
  rw [ht, ← hsplit]; ac_rfl
private theorem scNeg_mul {w : Nat} (hw : ValidWidth w) (scBv : BitVec 64) (x : BitVec w) : (scBv *
    0xFFFFFFFFFFFFFFFF#64).truncate w * x = scBv.truncate w * -x := by
  rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw)]
  simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]
private theorem acc_pop {d : DagView} {w cap : Nat} {sW aW aW0 : List (BitVec 64)} {spB sp1 aB aL0
    sign : BitVec 64} {rT : BitVec 32} {vmT : List UInt32} (htotN32 : d.nNodes < 2 ^ 32) (hspLe :
    spB.toNat ≤ 32) (hspPos : 0 < spB.toNat) (hsp1Nat : sp1.toNat = spB.toNat - 1) (hsOk : ∀ i <
    spB.toNat, (sW.getD (2 * i) 0#64).toNat < d.nNodes ∧ d.nodeSortExt (sW.getD (2 * i) 0#64).toNat
    = .bv w) (hinv : ∀ val : Nat → BitVec w, IsBvHom d w val →
    let env := fun v => val (vmT.getD v 0).toNat
evalPoly env (termsSlice aW cap 0 aB.toNat) + evSum val (sPairs sW spB.toNat) = evalPoly env
    (termsSlice aW0 cap 0 aL0.toNat) + sign.truncate w * val rT.toNat) (h0 : 2 * sp1.toNat <
    sW.length) (h1 : 2 * sp1.toNat + 1 < sW.length) :
    let t64 := sW.getD (2 * sp1.toNat) 0#64; let scBv := sW.getD (2 * sp1.toNat + 1) 0#64
    let t32 := BitVec.setWidth 32 t64
sW[2 * sp1.toNat]'h0 = t64 ∧ sW[2 * sp1.toNat + 1]'h1 = scBv ∧ t32.toNat < d.nNodes ∧ d.nodeSortExt
    t32.toNat = .bv w ∧ ∀ val : Nat → BitVec w, IsBvHom d w val →
    let env := fun v => val (vmT.getD v 0).toNat
evalPoly env (termsSlice aW cap 0 aB.toNat) + (evSum val (sPairs sW sp1.toNat) + scBv.truncate w *
    val t32.toNat) = evalPoly env (termsSlice aW0 cap 0 aL0.toNat) + sign.truncate w * val rT.toNat
    := by
  dsimp only
  have hg0 : sW[2 * sp1.toNat]'h0 = sW.getD (2 * sp1.toNat) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
  have hg1 : sW[2 * sp1.toNat + 1]'h1 = sW.getD (2 * sp1.toNat + 1) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have ⟨htid64Lt, htid64Sort⟩ := hsOk sp1.toNat (by omega)
  have htid32Nat : (BitVec.setWidth 32 (sW.getD (2 * sp1.toNat) 0#64)).toNat = (sW.getD (2 *
    sp1.toNat) 0#64).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans htid64Lt htotN32)]
  refine ⟨hg0, hg1, by rwa [htid32Nat], by rwa [htid32Nat], fun val hHom => ?_⟩
  have h := hinv val hHom
  rw [show spB.toNat = sp1.toNat + 1 by omega, sPairs_succ, evSum_snoc,
    ← htid32Nat] at h
  exact h
private theorem refoc_node {iP cP sp0 wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState} {stk
    soa : List (BitVec 64)} {t0 t1 t2 t3 : BitVec 64} {F : Mem 64 → Prop} {nid : Nat} {m : Mem 64}
    (hdag : RawDagFramed true iP in0 cP cert) (hnid : nid < rawNodeBound true in0 cert) (hm : (array
    (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [t0, t1, t2, t3] ⋆ array (t := i64) (sp0 +
    1024#64) soa ⋆ (region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆
    region (sp0 + 800#64) 224 ⋆ F))) m) : ∃ R, (bytes (rawNodeAddr iP cP in0 cert nid) (rawNodeRec
    in0 cert nid).toBytes ⋆ R) m := by
  have hmB : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
    bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [t0, t1, t2, t3] ⋆ region (sp0 + 800#64)
    224 ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := sep_cast hm
    (by unfold cpcBufs; simp only [↓reduceIte]; ac_rfl)
  exact focus_rawNodeRec hdag hnid hmB
private def mkP2 (sp1V scrV addrV scV : Val i64) (c2 : Val .bool) (tail : Tup Val [i64] → Expr Val
  Cont [i64]) : Expr Val Cont [i64] := .jnz (Arg.var c2) (.ret (Arg.imm 18446744073709551615, ()))
  (.let_ (Op.mk (.shl i64) (Arg.var sp1V, Arg.imm 1, ())) fun q1 => .let_ (Op.mk (.mul i64) (Arg.var
  q1.fst, Arg.imm 8, ())) fun q2 => .let_ (Op.mk (.add i64) (Arg.var scrV, Arg.var q2.fst, ())) fun
  q3 => .load i32 (Arg.var addrV) fun ld0 => .let_ (Op.mk (.zext 32 64) (Arg.var ld0, ())) fun z0 =>
  .store (t := i64) (Arg.var z0.fst) (Arg.var q3.fst) (.let_ (Op.mk (.shl i64) (Arg.var sp1V,
  Arg.imm 1, ())) fun q4 => .let_ (Op.mk (.add i64) (Arg.var q4.fst, Arg.imm 1, ())) fun q5 => .let_
  (Op.mk (.mul i64) (Arg.var q5.fst, Arg.imm 8, ())) fun q6 => .let_ (Op.mk (.add i64) (Arg.var
  scrV, Arg.var q6.fst, ())) fun q7 => .store (t := i64) (Arg.var scV) (Arg.var q7.fst) (.let_
  (Op.mk (.add i64) (Arg.var sp1V, Arg.imm 1, ())) fun q8 => .let_ (Op.mk (.shl i64) (Arg.var
  q8.fst, Arg.imm 1, ())) fun q9 => .let_ (Op.mk (.mul i64) (Arg.var q9.fst, Arg.imm 8, ())) fun q10
  => .let_ (Op.mk (.add i64) (Arg.var scrV, Arg.var q10.fst, ())) fun q11 => .let_ (Op.mk (.add i64)
  (Arg.var addrV, Arg.imm 4, ())) fun q12 => .load i32 (Arg.var q12.fst) fun ld1 => .let_ (Op.mk
  (.zext 32 64) (Arg.var ld1, ())) fun z1 => .store (t := i64) (Arg.var z1.fst) (Arg.var q11.fst)
  (.let_ (Op.mk (.add i64) (Arg.var sp1V, Arg.imm 1, ())) fun q13 => .let_ (Op.mk (.shl i64)
  (Arg.var q13.fst, Arg.imm 1, ())) fun q14 => .let_ (Op.mk (.add i64) (Arg.var q14.fst, Arg.imm 1,
  ())) fun q15 => .let_ (Op.mk (.mul i64) (Arg.var q15.fst, Arg.imm 8, ())) fun q16 => .let_ (Op.mk
  (.add i64) (Arg.var scrV, Arg.var q16.fst, ())) fun q17 => tail q17))))
private theorem acc_doPush2 {Γ : Env} {Q : Post [i64]} {X : XPost} {sp0 iP cP wP : BitVec 64}
    {in0 cert : List UInt8} {st : CpcState} {t32 : BitVec 32} {sp1 scBv tm0 tm1 tm2 tm3 : BitVec
    64} {sW aW : List (BitVec 64)} {nr : NodeRec} {Rnode F : Mem 64 → Prop} {ml : Mem 64} (hdag :
    RawDagFramed true iP in0 cP cert) (htLtN : t32.toNat < rawNodeBound true in0 cert) (hstkL :
    sW.length = 64) (hspLe : sp1.toNat < 32)
    (hsh0 : (sp1 <<< (OfNat.ofNat 1 : Nat)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 * sp1.toNat)))
    (hsh1 : ((sp1 <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)) * (8 : Val i64) =
      BitVec.ofNat 64 (8 * (2 * sp1.toNat + 1)))
    (hsh2 : ((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)) * (8 : Val i64) =
      BitVec.ofNat 64 (8 * (2 * sp1.toNat + 2)))
    (hsh3 : (((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)) * (8 : Val i64) =
      BitVec.ofNat 64 (8 * (2 * sp1.toNat + 3)))
    (ha0Eq : (rawNodeRec in0 cert t32.toNat).a0 = nr.a0.toBitVec)
    (ha1Eq : (rawNodeRec in0 cert t32.toNat).a1 = nr.a1.toBitVec)
    (hmN : (bytes (rawNodeAddr iP cP in0 cert t32.toNat) (rawNodeRec in0 cert t32.toNat).toBytes ⋆
      Rnode) ml)
    (hmStkL : (array (t := i64) sp0 sW ⋆ (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆
      array (t := i64) (sp0 + 1024#64) aW ⋆ (region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP
      cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 800#64) 224 ⋆ F))) ml)
    (hrFL : wp Γ Q X (.ret (Arg.imm 18446744073709551615, ())) ml)
    (tail : Tup Val [i64] → Expr Val Cont [i64])
    (htail : ∀ (_hsp2Le : sp1.toNat + 2 ≤ 32) (_hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2)
      (m1c : Mem 64), (array (t := i64) sp0 (((sW.set (2 * sp1.toNat)
        (BitVec.setWidth 64 nr.a0.toBitVec)).set (2 * sp1.toNat + 1) scBv).set
        (2 * sp1.toNat + 2) (BitVec.setWidth 64 nr.a1.toBitVec)) ⋆
      (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆
      (region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0
      + 800#64) 224 ⋆ F))) m1c →
      wp Γ Q X (tail (sp0 + BitVec.ofNat 64 (8 * (2 * sp1.toNat + 3)), ())) m1c) :
    wp Γ Q X (mkP2 sp1 sp0 (rawNodeAddr iP cP in0 cert t32.toNat) scBv
      (BitVec.ult 32 (sp1 + 2)) tail) ml := by
  let raw := rawNodeRec in0 cert t32.toNat
  unfold mkP2; wjz0f hrFL (fun hsp2B => ?_)
  have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 := bv64_add_toNat
    (by rw [show (2#64).toNat = 2 from rfl]; omega)
  have hsp2Le : sp1.toNat + 2 ≤ 32 := by
    have h : ¬ 32 < (sp1 + 2#64).toNat := by
      dsimp [Arg.val] at hsp2B; simpa [BitVec.ult] using hsp2B
    omega
  c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
  rw [ha0Eq]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
  c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1b hm1b => ?_
  obtain ⟨_, hmN1⟩ := refoc_node hdag htLtN hm1b
  change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ _) m1b at hmN1
  c0s; refine wp_load_bytes_off 4 rfl (by decide) hmN1 rfl rlen rlen raw.slice_a1 ?_
  rw [ha1Eq]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 2) (by simp [hstkL]; omega) hm1b
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh2) fun m1c hm1c => ?_
  c0_hstraight; rw [hsh3]; exact htail hsp2Le hsp2Nat m1c hm1c
private theorem acc_binop_push {Γ : Env} {Q : Post [i64]} {X : XPost} {d : DagView} {w cap : Nat}
    {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState} {t32 rT : BitVec 32} {sp1
    scBv sc1 aB aL0 sign tm0 tm1 tm2 tm3 : BitVec 64} {sW aW aW0 : List (BitVec 64)} {nr : NodeRec}
    {vmT : List UInt32} {Rnode F : Mem 64 → Prop} {ml : Mem 64}
    (hdag : RawDagFramed true iP in0 cP cert) (htLtN : t32.toNat < rawNodeBound true in0 cert)
    (htLt : t32.toNat < d.nNodes) (h0N : nr.a0.toNat < t32.toNat) (h1N : nr.a1.toNat < t32.toNat)
    (h0S : d.nodeSortExt nr.a0.toNat = .bv w) (h1S : d.nodeSortExt nr.a1.toNat = .bv w)
    (hstkL : sW.length = 64) (hspLe : sp1.toNat < 32)
    (hsh0 : (sp1 <<< (OfNat.ofNat 1 : Nat)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 * sp1.toNat)))
    (hsh1 : ((sp1 <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)) * (8 : Val i64) =
      BitVec.ofNat 64 (8 * (2 * sp1.toNat + 1)))
    (hsh2 : ((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)) * (8 : Val i64) =
      BitVec.ofNat 64 (8 * (2 * sp1.toNat + 2)))
    (hsh3 : (((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)) * (8 : Val i64) =
      BitVec.ofNat 64 (8 * (2 * sp1.toNat + 3)))
    (ha0Eq : (rawNodeRec in0 cert t32.toNat).a0 = nr.a0.toBitVec)
    (ha1Eq : (rawNodeRec in0 cert t32.toNat).a1 = nr.a1.toBitVec)
    (hmN : (bytes (rawNodeAddr iP cP in0 cert t32.toNat) (rawNodeRec in0 cert t32.toNat).toBytes ⋆
      Rnode) ml)
    (hmStkL : (array (t := i64) sp0 sW ⋆ (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆
      array (t := i64) (sp0 + 1024#64) aW ⋆ (region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP
      cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 800#64) 224 ⋆ F))) ml)
    (hrFL : wp Γ Q X (.ret (Arg.imm 18446744073709551615, ())) ml)
    (hsOk : ∀ i < sp1.toNat, (sW.getD (2 * i) 0#64).toNat < d.nNodes ∧
      d.nodeSortExt (sW.getD (2 * i) 0#64).toNat = .bv w)
    (hiS : ∀ val : Nat → BitVec w, IsBvHom d w val →
      let env := fun v => val (vmT.getD v 0).toNat
      evalPoly env (termsSlice aW cap 0 aB.toNat) + (evSum val (sPairs sW sp1.toNat) +
        scBv.truncate w * val t32.toNat) = evalPoly env (termsSlice aW0 cap 0 aL0.toNat) +
        sign.truncate w * val rT.toNat)
    (halg : ∀ val : Nat → BitVec w, IsBvHom d w val →
      scBv.truncate w * val t32.toNat = scBv.truncate w * val nr.a0.toNat + sc1.truncate w * val
        nr.a1.toNat)
    (nextExpr : Expr Val Cont [i64])
    (hnext : let stk' := (((sW.set (2 * sp1.toNat) (BitVec.setWidth 64 nr.a0.toBitVec)).set
        (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2)
        (BitVec.setWidth 64 nr.a1.toBitVec)).set (2 * sp1.toNat + 3) sc1
      sp1.toNat + 2 ≤ 32 → (sp1 + 2#64).toNat = sp1.toNat + 2 → ∀ m1,
      (array (t := i64) sp0 stk' ⋆ (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆
        array (t := i64) (sp0 + 1024#64) aW ⋆ (region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP
        cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 800#64) 224 ⋆ F))) m1 →
      (∀ i < (sp1 + 2#64).toNat, (stk'.getD (2 * i) 0#64).toNat < d.nNodes ∧
        d.nodeSortExt (stk'.getD (2 * i) 0#64).toNat = .bv w) →
      (∀ val : Nat → BitVec w, IsBvHom d w val →
        let env := fun v => val (vmT.getD v 0).toNat
        evalPoly env (termsSlice aW cap 0 aB.toNat) + evSum val (sPairs stk' (sp1 + 2#64).toNat) =
          evalPoly env (termsSlice aW0 cap 0 aL0.toNat) + sign.truncate w * val rT.toNat) →
      wp Γ Q X nextExpr m1) :
    wp Γ Q X (mkP2 sp1 sp0 (rawNodeAddr iP cP in0 cert t32.toNat) scBv (BitVec.ult 32 (sp1 + 2))
      fun q17 => .store (t := i64) (Arg.var sc1) (Arg.var q17.fst) nextExpr) ml := by
  refine acc_doPush2 hdag htLtN hstkL hspLe hsh0 hsh1 hsh2 hsh3 ha0Eq ha1Eq hmN hmStkL hrFL _
    fun hsp2Le hsp2Nat m1c hm1c => ?_
  c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) (by simp [hstkL]; omega) hm1c
    (by dsimp only [Arg.val]) fun m1 hm1 => ?_
  obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := sc1) hsp2Le hstkL
    (Nat.lt_trans h0N htLt) (Nat.lt_trans h1N htLt) h0S h1S hsOk
  refine hnext hsp2Le hsp2Nat m1 hm1 (by rw [hsp2Nat]; exact hokN) fun val hHom => ?_
  have heq := hiS val hHom; dsimp only at heq ⊢; rw [halg val hHom] at heq
  rw [hsp2Nat, hevStk val, ← heq]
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
  obtain ⟨hstkMulFit, houtFit, stk0, hstk0L, hmCarv⟩ := acc_carve0 hsF (m := m) (R := bytes iP in0 ⋆
    bytes cP cert ⋆ bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [t0, t1, t2, aL0] ⋆ region
    (sp0 + 800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW0 ⋆ F) (sep_cast hm (by ac_rfl))
  let Rbase : Mem 64 → Prop :=
    region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
    bytes wP st.toBytes ⋆ region (sp0 + 800#64) 224 ⋆ F
  let FullMem (stk : List (BitVec 64)) (a b c0 d0 : BitVec 64) (soa : List (BitVec 64)) :
      Mem 64 → Prop :=
    array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
    bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆
    array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
    region (sp0 + 800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ F
  have hmSt0 : (bytes wP st.toBytes ⋆ (array (t := i64) sp0 stk0 ⋆ region (sp0 + 512#64) 256 ⋆ bytes
    iP in0 ⋆ bytes cP cert ⋆ array (t := i64) (sp0 + 768#64) [t0, t1, t2, aL0] ⋆ region (sp0 +
    800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW0 ⋆ F)) m := sep_cast hmCarv (by ac_rfl)
  have hmTmp0 : (array (t := i64) (sp0 + 768#64) [t0, t1, t2, aL0] ⋆ (array (t := i64) sp0 stk0 ⋆
    array (t := i64) (sp0 + 1024#64) aW0 ⋆ Rbase)) m := sep_cast hmCarv
    (by dsimp only [Rbase]; ac_rfl)
  have hmStk0 : (array (t := i64) sp0 stk0 ⋆ (array (t := i64) (sp0 + 768#64) [t0, t1, t2, aL0] ⋆
    array (t := i64) (sp0 + 1024#64) aW0 ⋆ Rbase)) m := sep_cast hmCarv
    (by dsimp only [Rbase]; ac_rfl)
  unfold Func.wp cpc_bv_accum_expr_body; c0s; refine wp_load_state_0 hmSt0 rfl ?_; c0s; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0s; rw [hstCert]; c0s
  refine wp_ld64 (sp0 + 768#64) 3 (by simp) hmTmp0 (by dsimp [Arg.val]; rfl) ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; c0s
  refine bvp_wp_st64 sp0 0 (by omega) hmStk0 (by dsimp [Arg.val]; simp) fun m0a hm0a => ?_
  c0s; refine bvp_wp_st64 sp0 1 (by simp [hstk0L]) hm0a (by dsimp [Arg.val]; rfl) fun m0 hm0 => ?_
  let stkInit := (stk0.set 0 (BitVec.setWidth 64 rT)).set 1 sign
  change (array (t := i64) sp0 stkInit ⋆ _) m0 at hm0
  have hmSt_m0 : (bytes wP st.toBytes ⋆ (array (t := i64) sp0 stkInit ⋆ region (sp0 + 512#64) 256 ⋆
    bytes iP in0 ⋆ bytes cP cert ⋆ array (t := i64) (sp0 + 768#64) [t0, t1, t2, aL0] ⋆ region (sp0 +
    800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW0 ⋆ F)) m0 := sep_cast hm0
    (by dsimp only [Rbase]; ac_rfl)
  c0s; refine wp_load_state_u32 108 hmSt_m0 (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes
    ?_; rw [hsTN]; c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i64]) (fun (aB, spB, bB, ()) ml =>
      spB.toNat ≤ 32 ∧ aL0.toNat ≤ aB.toNat ∧ aB.toNat ≤ cB.toNat ∧
      ∃ (sW aW : List (BitVec 64)) (tm0 tm1 tm2 tm3 : BitVec 64), sW.length = 64 ∧ aW.length = 3 *
        cB.toNat ∧ FullMem sW tm0 tm1 tm2 tm3 aW ml ∧ (∀ i < spB.toNat, (sW.getD (2 * i) 0#64).toNat
        < d.nNodes ∧ d.nodeSortExt (sW.getD (2 * i) 0#64).toNat = .bv w) ∧
        ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
          evalPoly env (termsSlice aW cB.toNat 0 aB.toNat) + evSum val (sPairs sW spB.toNat) =
            evalPoly env (termsSlice aW0 cB.toNat 0 aL0.toNat) + sign.truncate w * val rT.toNat)
    (fun (_, _, bB, ()) _ => bB.toNat)
    (fun J hJ => by
      c0fg; obtain ⟨hok0, hev0⟩ := acc_init (sign := sign) hstk0L hrLt hrS
      exact hJ (aL0, 1#64, _, ()) m0 ⟨by decide, Nat.le_refl _, hacc0Le, stkInit, aW0, t0, t1, t2,
        aL0, by simp [stkInit, hstk0L], hsoa0L, sep_cast hmSt_m0 (by dsimp only [FullMem]; ac_rfl),
        hok0, fun val _ => by dsimp only [stkInit]; rw [hev0 val]⟩)
    (fun J (aB, spB, bB, ()) ml ⟨hspLe, haccGe0, haccLeCap, sW, aW, tm0, tm1, tm2, tm3, hstkL,
      hsoaL, hmL, hsOk, hinv⟩ ih => ?_)
  have hrF : ∀ (stk' soa' : List (BitVec 64)) (tm0' tm1' tm2' tm3' : BitVec 64) (m' : Mem 64),
    stk'.length = 64 → soa'.length = 3 * cB.toNat → FullMem stk' tm0' tm1' tm2' tm3' soa' m' → Q
    (0xFFFFFFFFFFFFFFFF#64, ()) m' := fun stk' soa' tm0' tm1' tm2' tm3' m' hsL hsoa' hm' =>
      hQ 0xFFFFFFFFFFFFFFFF#64 tm0' tm1' tm2' tm3' soa' m' hsoa' (acc_uncarve_all stk' soa' tm0'
        tm1' tm2' tm3' m' hsL hm') (fun h => absurd rfl h)
  have hrFL : Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := hrF sW aW tm0 tm1 tm2 tm3 ml hstkL hsoaL hmL
  c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
    (fun _ _ m' hm' => by
      subst m'; (try dsimp only [Blocks.get]); c0_hstraight; wjz0 hrFL (fun hsp0B => ?_)
      have hsp0 : spB.toNat = 0 := by
        have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hsp0B; exact hsp0B); rw [h]; rfl
      have hmTmpL : (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ (array (t := i64) sp0 sW
        ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆ Rbase)) ml := sep_cast hmL
        (by dsimp only [FullMem, Rbase]; ac_rfl)
      c0s; refine bvp_wp_st64 (sp0 + 768#64) 3 (by simp) hmTmpL (by dsimp [Arg.val]; rfl) fun m1 hm1
        => ?_
      change (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, aB] ⋆ _) m1 at hm1; c0fg
      refine hQ aB tm0 tm1 tm2 aB aW m1 hsoaL (acc_uncarve_all sW aW tm0 tm1 tm2 aB m1 hstkL
        (sep_cast hm1 (by dsimp only [FullMem, Rbase]; ac_rfl))) fun _ => ⟨rfl, haccGe0, haccLeCap,
        fun val hHom => ?_⟩
      have h1 := hinv val hHom; rw [hsp0] at h1
      simpa only [sPairs, evSum, List.range_zero, List.map_nil, List.foldl_nil, BitVec.add_zero]
        using h1)
    (fun Jexit hJexit => ?_)
  refine wp_jnz_split' (fun hspPosB => ?_) (fun _ => by c0fg; exact hJexit () ml rfl)
  c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0fg; exact hJexit () ml rfl)
  let sp1 := spB - 1#64; obtain ⟨hspPos, hbudPos, hsp1Nat, hbud1⟩ := pop_sp
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hspPosB; exact hspPosB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbudPosB; exact hbudPosB)
  change sp1.toNat = spB.toNat - 1 at hsp1Nat
  have ⟨hsh0, hsh1, hsh2, hsh3⟩ := acc_shl1 (sp1 := sp1) (by omega)
  have hmStkL : (array (t := i64) sp0 sW ⋆ (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆
    array (t := i64) (sp0 + 1024#64) aW ⋆ Rbase)) ml := sep_cast hmL
    (by dsimp only [FullMem, Rbase]; ac_rfl)
  c0s; refine wp_ld64 sp0 (2 * sp1.toNat) (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) ?_
  c0s; refine wp_ld64 sp0 (2 * sp1.toNat + 1) (by omega) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) ?_
  let t64 := sW.getD (2 * sp1.toNat) 0#64; let scBv := sW.getD (2 * sp1.toNat + 1) 0#64
  let t32 := BitVec.setWidth 32 t64
  obtain ⟨hg0, hg1, htLt, htS, hiS⟩ := acc_pop htotN32 hspLe hspPos hsp1Nat hsOk hinv (by omega)
    (by omega)
  rw [hg0, hg1]
  have hmCL : (bytes cP cert ⋆ (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆
    bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ region (sp0 +
    800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆ F)) ml := sep_cast hmL
    (by dsimp only [FullMem]; ac_rfl)
  c0_hstraight
  refine wp_loop_inv (ts := [i32, i64]) (fun (_, vC, ()) mlV => mlV = ml ∧ vC.toNat ≤ nvB.toNat)
    (fun (_, vC, ()) _ => nvB.toNat - vC.toNat)
    (fun Jv hJv => by c0fg; exact hJv (0#32, 0#64, ()) ml ⟨rfl, Nat.zero_le _⟩)
    (fun Jv (isVarC, vC, ()) mlV ⟨hmlV, hvLe⟩ ihV => ?_)
  subst mlV; c0_hstraight; refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => ?_)
  · have hvLt : vC.toNat < nvB.toNat := by
      dsimp [Arg.val, nvB] at hvLtB ⊢
      simpa [BitVec.ult] using (hvLtB : vC.ult (nvAndCap &&& 0xFFFFFFFF#64) = true)
    have hvo := bvp_vm_off4 (vC := vC) (by omega)
    c0_hstep_nobound; c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
    refine ⟨cP, cert, vmO, _, hvmP, hcF, by rw [hvo]; omega, hmCL, ?_⟩; dsimp only; c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0f; exact ihV (1#32, nvB, ()) ml (by dsimp only; omega) ⟨rfl, Nat.le_refl _⟩)
      (fun _ => by
        c0f; have hv1 : (vC + 1#64).toNat = vC.toNat + 1 := inc_nat (by omega)
        exact ihV (isVarC, vC + 1#64, ()) ml (by dsimp only; rw [hv1]; omega) ⟨rfl, by omega⟩)
  · obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt htLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
    have hchSorts := bvp_ch_sorts hctx htLt hnr
    have hmBL : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256
      ⋆ bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ region (sp0 +
      800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆ F)) ml := sep_cast hmL
      (by dsimp only [FullMem]; unfold cpcBufs; simp only [↓reduceIte]; ac_rfl)
    c0call hAddr; refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact htLt, hmBL, ?_⟩
    obtain ⟨Rnode, hmN⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) hmBL
    let raw := rawNodeRec in0 cert t32.toNat
    change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ Rnode) ml at hmN
    dsimp only; c0s
    refine wp_load_bytes_off 8 rfl (by decide) hmN (congrArg (_ + ·) rfl) rlen rlen raw.slice_op_ar
      ?_
    c0s; refine wp_load_bytes_off 8 rfl (by decide) hmN (congrArg (_ + ·) rfl) rlen rlen
      raw.slice_op_ar ?_
    c0_hstraight; c0_hstep_nobound
    refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_) (fun
      JnotAdd hJnotAdd => ?_)
    · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; c0s
      refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_) (fun
        JnotSub hJnotSub => ?_)
      · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; c0s
        refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_) (fun
          JnotNeg hJnotNeg => ?_)
        · subst m'; (try dsimp only [Blocks.get]); c0_hstraight; wjz0f hrFL (fun haccLtB => ?_)
          have haLt : aB.toNat < cB.toNat := by
            have h : ¬ cB.toNat ≤ aB.toNat := by
              dsimp [Arg.val] at haccLtB; simpa [BitVec.ule, cB] using haccLtB
            omega
          have hmMon : (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64)
            256 ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2] ⋆ (array (t := i64) (sp0 + 768#64
            + 24#64) [tm3] ⋆ array (t := i64) sp0 sW ⋆ region (sp0 + 800#64) 224 ⋆
               array (t := i64) (sp0 + 1024#64) aW ⋆ F)) ml := by
            have h := hmL; dsimp only [FullMem] at h; rw [tmp4_eq (sp0 + 768#64) tm0 tm1 tm2 tm3]
              at h
            framecalc using h
          c0call hMonom
          refine ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aSy, aN, st, vmO, w, tm0,
            tm1, tm2, _, hctx, hstEq, hw, hvmP, hvmO', htLt, htS, hstkMulFit, houtFit, hmMon, ?_⟩
          intro rcM cM m0M m1M m1 hrc01 hm1 hmonOk
          have hm1Full : FullMem sW cM m0M m1M tm3 aW m1 := by
            dsimp only [FullMem]; rw [tmp4_eq (sp0 + 768#64) cM m0M m1M tm3]; framecalc using hm1
          dsimp only; c0_hstraight; refine wp_jnz_split'
            (fun _ => by c0f; exact hrF sW aW cM m0M m1M tm3 m1 hstkL hsoaL hm1Full)
            (fun hrcNe0B => ?_)
          have hrc1 : rcM = 1#64 :=
            hrc01.resolve_left (beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hrcNe0B; exact
              hrcNe0B))
          have hmonEv := (hmonOk hrc1).2
          have hmTmp1 : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64)
            (sp0 + 1024#64) aW ⋆ array (t := i64) sp0 sW ⋆ Rbase)) m1 := sep_cast hm1Full
            (by dsimp only [FullMem, Rbase]; ac_rfl)
          have hmSoa1 : (array (t := i64) (sp0 + 1024#64) aW ⋆ (array (t := i64) (sp0 + 768#64) [cM,
            m0M, m1M, tm3] ⋆ array (t := i64) sp0 sW ⋆ Rbase)) m1 := sep_cast hm1Full
            (by dsimp only [FullMem, Rbase]; ac_rfl)
          obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30' haLt
          c0s; refine wp_ld64 (sp0 + 768#64) 0 (by simp) hmTmp1 (by dsimp [Arg.val]; simp) ?_; dsimp
            only [List.getElem_cons_zero]
          c0s; refine bvp_wp_st64 (sp0 + 1024#64) aB.toNat (by omega) hmSoa1
            (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx0) fun m2a hm2a => ?_
          let soa1a := aW.set aB.toNat (scBv * cM)
          change (array (t := i64) (sp0 + 1024#64) soa1a ⋆ _) m2a at hm2a
          have hmTmp2a : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64)
            (sp0 + 1024#64) soa1a ⋆ array (t := i64) sp0 sW ⋆ Rbase)) m2a := sep_cast hm2a
            (by ac_rfl)
          c0s; refine wp_ld64 (sp0 + 768#64) 1 (by simp) hmTmp2a (by dsimp [Arg.val]; rfl) ?_; dsimp
            only [List.getElem_cons_succ, List.getElem_cons_zero]
          c0s; refine bvp_wp_st64 (sp0 + 1024#64) (cB.toNat + aB.toNat)
            (by simp [soa1a, hsoaL]; omega) hm2a
            (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx1) fun m2b hm2b => ?_
          let soa1b := soa1a.set (cB.toNat + aB.toNat) m0M
          change (array (t := i64) (sp0 + 1024#64) soa1b ⋆ _) m2b at hm2b
          have hmTmp2b : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64)
            (sp0 + 1024#64) soa1b ⋆ array (t := i64) sp0 sW ⋆ Rbase)) m2b := sep_cast hm2b
            (by ac_rfl)
          c0s; refine wp_ld64 (sp0 + 768#64) 2 (by simp) hmTmp2b (by dsimp [Arg.val]; rfl) ?_; dsimp
            only [List.getElem_cons_succ, List.getElem_cons_zero]
          c0s; refine bvp_wp_st64 (sp0 + 1024#64) (2 * cB.toNat + aB.toNat)
            (by simp [soa1b, soa1a, hsoaL]; omega) hm2b
            (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx2) fun m2 hm2 => ?_
          let soa' := soa1b.set (2 * cB.toNat + aB.toNat) m1M
          change (array (t := i64) (sp0 + 1024#64) soa' ⋆ _) m2 at hm2; c0f
          have hacc1 : (aB + 1#64).toNat = aB.toNat + 1 := inc_nat (by omega)
          refine ih (aB + 1#64, sp1, bB - 1#64, ()) m2 hbud1
            ⟨by omega, by omega, by omega, sW, soa', cM, m0M, m1M, tm3, hstkL,
              by simp [soa', soa1b, soa1a, hsoaL], sep_cast hm2
                (by dsimp only [FullMem, Rbase]; ac_rfl),
              fun i hi => hsOk i (by omega), fun val hHom => ?_⟩
          dsimp only; rw [hacc1]; dsimp only [soa', soa1b, soa1a]
          exact acc_leaf hw haLt hsoaL (hmonEv val hHom) (hiS val hHom)
        · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
          c0_hstraight
          refine wp_jnz_split' (fun har1B => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
          c0_hstraight
          refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
          obtain ⟨har1, hopNeg⟩ := bvp_dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq hopEq
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B; exact har1B)
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB; exact hopNegB)
          rcases hchSorts.1 w htS har1 hopNeg with ⟨h0N, h0S⟩; c0_hstraight; wjz0f hrFL fun hb => ?_
          have hspLt32 : sp1.toNat < 32 := by
            have h : ¬ 32 ≤ sp1.toNat := by dsimp [Arg.val] at hb; simpa [BitVec.ule, sp1] using hb
            omega
          c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
          rw [ha0Eq]; c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
            (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
          c0s; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
            (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1 hm1 => ?_
          c0f; have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := inc_nat (by omega)
          let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
          let stk' := (sW.set (2 * sp1.toNat) (BitVec.setWidth 64 nr.a0.toBitVec)).set
            (2 * sp1.toNat + 1) scNeg
          change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
          obtain ⟨hokN, hevStk⟩ := acc_push1 (d := d) (sc1 := scNeg) hspLt32 hstkL (Nat.lt_trans h0N
            htLt) h0S (fun i hi => hsOk i (by omega))
          refine ih (aB, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
            ⟨by rw [hsp1_1]; omega, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3,
              by simp [stk', hstkL], hsoaL, sep_cast hm1 (by dsimp only [FullMem, Rbase]; ac_rfl),
              by rw [hsp1_1]; exact hokN, fun val hHom => ?_⟩
          dsimp only; have hev := ((hHom.2 t32.toNat htLt nr hnr htS).1 har1 hopNeg)
          have heq := hiS val hHom; dsimp only at heq; rw [hev] at heq
          rw [hsp1_1]; dsimp only [stk', scNeg]; rw [hevStk val, scNeg_mul hw, ← heq]
      · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotSub () ml rfl)
        c0_hstraight
        refine wp_jnz_split' (fun har2B => ?_) (fun _ => by c0fg; exact hJnotSub () ml rfl)
        c0_hstraight
        refine wp_jnz_split' (fun hopSubB => ?_) (fun _ => by c0fg; exact hJnotSub () ml rfl)
        obtain ⟨har2, hSb⟩ := bvp_dec_ar_op .inline2 NodeOp.bvsub.toUInt16 harEq hopEq
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopSubB; exact hopSubB)
        rcases hchSorts.2 w htS har2 (Or.inr (Or.inl hSb)) with ⟨h0N, h1N, h0S, h1S⟩; c0_hstraight
        refine acc_binop_push hdag (by rw [hnbE]; exact htLt) htLt h0N h1N h0S h1S hstkL
          (by omega) hsh0 hsh1 hsh2 hsh3 ha0Eq ha1Eq hmN hmStkL hrFL
          (fun i hi => hsOk i (by omega)) hiS (fun val hHom => by
            have hev := (hHom.2 t32.toNat htLt nr hnr htS).2.2.1 har2 hSb
            rw [hev, BitVec.sub_eq_add_neg, BitVec.mul_add, ← scNeg_mul hw]; rfl) _
          fun hsp2Le hsp2Nat m1 hm1 hok' hinv' => by
            c0f; exact ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1 ⟨hsp2Nat ▸ hsp2Le, haccGe0,
              haccLeCap, _, aW, tm0, tm1, tm2, tm3, by simp [hstkL], hsoaL, sep_cast hm1
                (by dsimp only [FullMem, Rbase]; ac_rfl), hok', hinv'⟩
    · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
      c0_hstraight
      refine wp_jnz_split' (fun har2B => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
      c0_hstraight
      refine wp_jnz_split' (fun hopAddB => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
      obtain ⟨har2, hopAdd⟩ := bvp_dec_ar_op .inline2 NodeOp.bvadd.toUInt16 harEq hopEq
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopAddB; exact hopAddB)
      rcases hchSorts.2 w htS har2 (Or.inl hopAdd) with ⟨h0N, h1N, h0S, h1S⟩; c0_hstraight
      refine acc_binop_push hdag (by rw [hnbE]; exact htLt) htLt h0N h1N h0S h1S hstkL
        (by omega) hsh0 hsh1 hsh2 hsh3 ha0Eq ha1Eq hmN hmStkL hrFL
        (fun i hi => hsOk i (by omega)) hiS (fun val hHom => by
          have hev := (hHom.2 t32.toNat htLt nr hnr htS).2.1 har2 hopAdd
          rw [hev, BitVec.mul_add]) _
        fun hsp2Le hsp2Nat m1 hm1 hok' hinv' => by
          c0f; exact ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1 ⟨hsp2Nat ▸ hsp2Le, haccGe0,
            haccLeCap, _, aW, tm0, tm1, tm2, tm3, by simp [hstkL], hsoaL, sep_cast hm1
              (by dsimp only [FullMem, Rbase]; ac_rfl), hok', hinv'⟩
#assert_std3 cpc_bv_neg_poly_acc_wp
#assert_std3 cpc_bv_read_monom_wp
#assert_std3 cpc_bv_accum_expr_wp
#assert_std3 cpc_bv_check_poly_match_wp
#assert_std3 cpc_bv_check_diff_eq_wp
#assert_std3 cpc_bv_check_sop_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
