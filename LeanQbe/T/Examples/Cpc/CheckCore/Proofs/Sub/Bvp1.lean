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
FrameCalc WP soundness for the first 6 BvPoly C0 functions in `Cpc.CheckCore.Src.SubBvpLrat`:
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
public section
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
private theorem wp_st64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {v a : Arg Val i64} {cont :
    Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (8 * i)) (hcont : ∀ m', (array (t := i64) base (xs.set i v.val) ⋆ R) m' →
    wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont
private theorem arr64_eq :
    ∀ (a : BitVec 64) (xs : List (BitVec 64)), array64 a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, _ :: xs => by simp only [array64, arr64_eq _ xs]; rfl
private theorem workAt_eq (wP : BitVec 64) (wl : WorkLayout) (rS : Nat) (ws : CpcWork) : CpcWork.At
    wP wl rS ws = (bytes wP ws.state.toBytes ⋆ array (t := i32) (wP + BitVec.ofNat 64 wl.factOff)
    ws.fact ⋆ array (t := i32) (wP + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t := i32) (wP +
    BitVec.ofNat 64 wl.markOff) ws.mark ⋆ region (wP + BitVec.ofNat 64 wl.scratchOff) rS) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact, CpcWork.scope,
    CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm
private theorem getD_set_eq {α : Type} {xs : List α} {i : Nat} {v d : α} (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
private theorem getD_set_ne {α : Type} {xs : List α} {i j : Nat} {v d : α} (hne : j ≠ i) : (xs.set i
    v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
private theorem or_shl32 {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^ 32) :
    (lo ||| (hi <<< 32)).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  have hsh : (hi <<< 32).toNat = hi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_or, hsh]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  by_cases hi32 : i < 32
  · have h1 : (hi.toNat * 2 ^ 32).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp; omega
    have h2 : (lo.toNat + 2 ^ 32 * hi.toNat).testBit i = lo.toNat.testBit i := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo]; simp [hi32]
    rw [h1, h2, Bool.or_false]
  · have hge : 32 ≤ i := by omega
    have h1 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo
      (Nat.pow_le_pow_right (by decide) hge))
    have h2 : (lo.toNat + 2 ^ 32 * hi.toNat).testBit i = (hi.toNat * 2 ^ 32).testBit i := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlo, Nat.mul_comm hi.toNat,
        Nat.testBit_two_pow_mul]; simp [hi32, hge]
    rw [h1, h2, Bool.false_or]
private theorem rd64_tb8 (w : BitVec 64) : auxRd64 (Int.toBytes 8 w.toInt) 0 = w := by
  have hlen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
  rcases hbs : Int.toBytes 8 w.toInt with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ |
    ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (rw [hbs] at hlen; simp at hlen)
  have hof := _root_.ofBytes_toBytes 8 w.toInt; rw [hbs] at hof
  have htake : (w.toInt).take 64 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]; have := w.isLt; cases w.msb
    · simp; exact Int.emod_eq_of_lt (by omega) (by omega)
    · simp only [↓reduceIte]
      rw [show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl]; omega
  rw [show 8 * 8 = 64 from rfl, htake] at hof
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  have hnat : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat + 2 ^ 32 *
    (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat) = w.toNat := by
    simp only [Int.ofBytes, List.foldr] at hof; omega
  apply BitVec.eq_of_toNat_eq; unfold auxRd64
  rw [or_shl32 (auxRd32_lt _ _) (auxRd32_lt _ _)]; unfold auxRd32
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; exact hnat
private theorem rd64_bo_getD :
    ∀ (ws : List (BitVec 64)) (k : Nat), k < ws.length → auxRd64 (bytesOf (t := i64) ws) (8 * k) =
      ws.getD k 0#64
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) 0 = w
    have htk : (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).take 8 = Int.toBytes 8 w.toInt :=
      List.take_left' (Int.toBytes_length 8 w.toInt)
    rw [← auxRd64_take (n := 8) (by omega), htk, rd64_tb8]
  | w :: rest, k + 1, hk => by
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest) (8 * (k + 1)) = rest.getD k
      0#64
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← auxRd64_drop,
      List.drop_left' (Int.toBytes_length 8 w.toInt)]
    exact rd64_bo_getD rest k (Nat.lt_of_succ_lt_succ hk)
private theorem rd64_cert_bo {cert : List UInt8} {off k : Nat} {ws : List (BitVec 64)} (hbo :
    bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length)) (hk : k < ws.length) : auxRd64
    cert (off + 8 * k) = ws.getD k 0#64 := by
  rw [← auxRd64_drop, ← auxRd64_take (n := 8 * ws.length) (by omega), ← hbo]
  exact rd64_bo_getD ws k hk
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
private theorem eq_of_sub0 {w : Nat} {a b : BitVec w} (h : a - b = 0#w) : a = b := by
  have h1 := congrArg (· + b) h; rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1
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
private theorem u16_of_bv32 {u want : UInt16} {v : BitVec 32} (h : BitVec.ofNat 32 u.toNat = v) (hw
    : v.toNat = want.toNat) : u = want := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, hw] at hn
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
private theorem ar_of_bv32 {ar want : ArityCode} {v : BitVec 32} (h : BitVec.ofNat 32
    ar.toUInt16.toNat = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want := by
  have h1 := u16_of_bv32 h hw; cases ar <;> cases want <;> first | rfl | cases h1
private theorem nodeRec?_of_lt {p : Prob} {c : Cert} {nid : Nat} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) : ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  unfold DagView.nodeRec?; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp [DagView.nNodes] at hnid; omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩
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
private theorem vnt_nil (mode : WfMode) (pool : Array UInt32) (lits : Array UInt64) (sorts : Array
    SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (acc : Array ValidNodeInfo)
    : validateNodeTableMode? mode pool lits sorts syms symRecs [] acc = some acc := by
  cases mode <;> rfl
private theorem vnt_cons (mode : WfMode) (pool : Array UInt32)
    (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) (r : NodeRec) (rs : List NodeRec) (acc : Array ValidNodeInfo) :
    validateNodeTableMode? mode pool lits sorts syms symRecs (r :: rs) acc =
      match validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
      | none => none
      | some info =>
        validateNodeTableMode? mode pool lits sorts syms symRecs rs (acc.push info) := by
  cases mode
  · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?]; rfl
  · rfl
private theorem vnt_inv (mode : WfMode) (pool : Array UInt32)
    (lits : Array UInt64) (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
    (symRecs : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo), validateNodeTableMode? mode pool lits
      sorts syms symRecs rs acc = some out → ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧
      ∀ k (hk : k < rs.length), ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
      out[acc.size + k]? = some info ∧ validateNodeRecMode? mode pool lits sorts syms symRecs pref
      (rs[k]'hk) = some info
  | [], acc, out, h => by
    rw [vnt_nil] at h; cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: rs, acc, out, h => by
    rw [vnt_cons] at h
    cases hr : validateNodeRecMode? mode pool lits sorts syms symRecs acc r with
    | none => simp [hr] at h
    | some info =>
      simp only [hr] at h
      rcases vnt_inv mode pool lits sorts syms symRecs rs (acc.push info) out h with ⟨hp1, hsz1,
        hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨by rw [Array.size_push]; omega, fun i hi => by
          rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_lt hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
        rw [Array.getElem_push_eq] at h1; exact ⟨acc, info, by omega, hpfx, by simpa using h1, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'
        exact ⟨pref, info', by omega, hppfx, by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using
          hget', hres'⟩
private theorem vdag_nodes {wfMode : WfMode} {p : Prob} {c : Cert} {aS : Array SmtSort} {aSy : Array
    (SymKind × FunSig)} {aN : Array ValidNodeInfo} (hvt : validateDagTablesMode? wfMode ⟨p, c⟩ =
    some (aS, aSy, aN)) {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hnr :
    (⟨p, c⟩ : DagView).nodeRec? nid = some nr) : ∃ (pool : Array UInt32) (lits : Array UInt64)
    (sorts : Array SmtSort) (syms : Array (SymKind × FunSig)) (symRecs : Array SymRec) (pref : Array
    ValidNodeInfo) (info : ValidNodeInfo), pref.size = nid ∧ ArrayPrefix pref aN ∧ aN[nid]? = some
    info ∧ validateNodeRecMode? wfMode pool lits sorts syms symRecs pref nr = some info := by
  have htables : ∃ pSorts pSyms pNodes, validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms
    p.syms p.nodes.toList #[] = some pNodes ∧ validateNodeTableMode? wfMode c.poolX c.litsX aS aSy
    (p.syms ++ c.symsX) c.nodesX.toList pNodes = some aN := by cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with ⟨_, pSorts, pSyms, pNodes, hvp, _, _,
        hnC', _, _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP', _, _⟩
      exact ⟨pSorts, pSyms, pNodes,
        by simpa [validateNodeTableMode?] using hnP',
        by simpa [validateNodeTableMode?] using hnC'⟩
    | fullDtQuant =>
      unfold validateDagTablesMode? at hvt; by_cases hcWf : c.wellFramedB = true
      · simp only [hcWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind,
          Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hvt
        rcases hvt with ⟨⟨pS, pSy, pN⟩, hvp, aS, _, aSy, _, aN, hnC, rfl, rfl, rfl⟩
        unfold validateProbTablesMode? at hvp; by_cases hpWf : p.wellFramedB = true
        · simp only [hpWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind,
            Option.bind_eq_some_iff] at hvp
          rcases hvp with ⟨pS', _, pSy', _, hrest⟩
          by_cases hdt : dtDeclsWfWithTablesB pS' pSy' p.dt = true
          · simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff]
              at hrest
            rcases hrest with ⟨pN', hnP, hrest2⟩
            by_cases hab : (allBoolNodeIdsB pN' p.asserts.toList && allBoolNodeIdsB pN'
              p.lemmas.toList) = true
            · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrest2
              rcases hrest2 with ⟨rfl, rfl, rfl⟩; exact ⟨pS', pSy', pN', hnP, hnC⟩
            · simp [hab] at hrest2
          · simp [hdt] at hrest
        · simp [hpWf] at hvp
      · simp [hcWf] at hvt
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP', hnC'⟩
  rcases vnt_inv wfMode p.pool p.lits pSorts pSyms p.syms p.nodes.toList #[] pNodes hnP' with ⟨_,
    hpSz, hpItems⟩
  rcases vnt_inv wfMode c.poolX c.litsX aS aSy (p.syms ++ c.symsX) c.nodesX.toList pNodes aN hnC'
    with ⟨hpfxN, _, hcItems⟩
  simp only [Array.size_empty, Nat.zero_add, Array.length_toList] at hpSz
  by_cases hlt : nid < p.nodes.size
  · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hppfx, hgetP, hvn⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hvn
    simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    have hgetAll : aN[nid]? = some info := by
      have h1 := hpfxN.2 nid (by omega)
      have h2 : pNodes[nid]'(by omega) = info := Option.some.inj ((Array.getElem?_eq_getElem
        (by omega)).symm.trans hgetP)
      rwa [h2] at h1
    exact ⟨p.pool, p.lits, pSorts, pSyms, p.syms, pref, info, hpsz, arrayPrefix_trans hppfx hpfxN,
      hgetAll, hvn⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp [DagView.nNodes] at hnid; omega
    rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with ⟨pref, info, hpsz, hppfx,
      hgetAll, hvn⟩
    rw [hpSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz hgetAll
    rw [Array.getElem_toList] at hvn
    simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    exact ⟨c.poolX, c.litsX, aS, aSy, p.syms ++ c.symsX, pref, info, hpsz, hppfx, hgetAll, hvn⟩
private theorem bv_ch_sorts {wfMode : WfMode} {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob}
    {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array
    ValidNodeInfo} (hctx : RawDagCtx wfMode iP cP in0 cert p rom c aS aSy aN) {nid : Nat} {nr :
    NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some
    nr) :
    let d : DagView := ⟨p, c⟩
(∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline1 → nr.op = NodeOp.bvneg.toUInt16 → nr.a0.toNat <
    nid ∧ d.nodeSortExt nr.a0.toNat = .bv w) ∧ (∀ w, d.nodeSortExt nid = .bv w → nr.ar = .inline2 →
    (nr.op = NodeOp.bvadd.toUInt16 ∨ nr.op = NodeOp.bvsub.toUInt16 ∨ nr.op = NodeOp.bvmul.toUInt16)
    → nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧ d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt
    nr.a1.toNat = .bv w) := by
  dsimp only; have hinv := rawDagCtx_inv hctx
  have haNodesSz : aN.size = (⟨p, c⟩ : DagView).nNodes :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodePack := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases vdag_nodes hctx.2.2.2.1 hnid hnr with ⟨pool, lits, sorts, syms, _, pref, info, hpsz, hppfx,
    hgetNid, hvn⟩
  have hnidSz : nid < aN.size := by rw [haNodesSz]; exact hnid
  have hinfoEq : info.sort = (⟨p, c⟩ : DagView).nodeSortExt nid := by
    have h1 : aN[nid]'hnidSz = info := Option.some.inj ((Array.getElem?_eq_getElem
      hnidSz).symm.trans hgetNid)
    rw [← h1]; exact (hnodePack nid hnidSz).2.1
  have hprefSort : ∀ k (hk : k < pref.size),
      (pref[k]'hk).sort = (⟨p, c⟩ : DagView).nodeSortExt k := fun k hk => by
    rw [← arrayPrefix_getElem hppfx hk]; exact (hnodePack k (Nat.lt_of_lt_of_le hk hppfx.1)).2.1
  have hvnBase : (nr.ar = .inline1 ∨ (nr.ar = .inline2 ∧ nr.op ≠ NodeOp.dtTester.toUInt16)) →
    validateNodeRec? pool lits sorts syms pref nr = some info := by intro hcase; cases wfMode with
    | qfBasic => exact hvn
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvn; by_cases hs : nr.sortId.toNat < sorts.size
      · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind] at hvn
        cases hop : NodeOp.ofUInt16? nr.op with
        | none => simp [hop] at hvn
        | some op =>
          simp only [hop] at hvn; rcases hcase with har1 | ⟨har2, hneDt⟩
          · simpa only [har1] using hvn
          · have hopNe : (op == .dtTester) = false := by
              cases op <;> first | rfl | exact (hneDt (toUInt16_of_nodeOpOfUInt16? hop).symm).elim
            simpa only [har2, hopNe, Bool.false_eq_true, ↓reduceIte] using hvn
      · simp [hs] at hvn
  refine ⟨?_, ?_⟩
  · intro w hns har1 hopNeg; have hv0 := hvnBase (Or.inl har1); unfold validateNodeRec? at hv0
    by_cases hs : nr.sortId.toNat < sorts.size
    · have hop1 : NodeOp.ofUInt16? nr.op = some .bvneg := by rw [hopNeg]; rfl
      simp only [hs, ↓reduceDIte, Bind.bind, Option.bind, hop1, har1] at hv0
      split at hv0 <;> try contradiction
      rename_i hb; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
      have h0P : nr.a0.toNat < pref.size := by omega
      split at hv0 <;> try contradiction
      rename_i hchk; cases Option.some.inj hv0
      have hdecl : sorts[nr.sortId.toNat] = .bv w := hinfoEq.trans hns
      unfold checkOpTypingB at hchk; simp only [List.map, h0P, ↓reduceDIte, hdecl] at hchk
      cases hc0 : pref[nr.a0.toNat].sort <;> simp [hc0] at hchk
      subst hchk; exact ⟨by omega, (hprefSort _ h0P).symm.trans hc0⟩
    · simp [hs] at hv0
  · intro w hns har2 hop2
    have hneDt : nr.op ≠ NodeOp.dtTester.toUInt16 := by
      rcases hop2 with h | h | h <;> (rw [h]; decide)
    have hv0 := hvnBase (Or.inr ⟨har2, hneDt⟩); unfold validateNodeRec? at hv0
    by_cases hs : nr.sortId.toNat < sorts.size
    · simp only [hs, ↓reduceDIte, Bind.bind, Option.bind, har2] at hv0
      have hbin : ∀ {op : NodeOp}, NodeOp.ofUInt16? nr.op = some op → (op = .bvadd ∨ op = .bvsub ∨
        op = .bvmul) → nr.a0.toNat < nid ∧ nr.a1.toNat < nid ∧ (⟨p, c⟩ : DagView).nodeSortExt
        nr.a0.toNat = .bv w ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .bv w := by
        intro op hop1 hkind; simp only [hop1] at hv0; split at hv0 <;> try contradiction
        rename_i hb; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
        have h0P : nr.a0.toNat < pref.size := by omega
        have h1P : nr.a1.toNat < pref.size := by omega
        split at hv0 <;> try contradiction
        rename_i hchk; cases Option.some.inj hv0
        have hdecl : sorts[nr.sortId.toNat] = .bv w := hinfoEq.trans hns
        unfold checkOpTypingB at hchk; simp only [List.map, h0P, h1P, ↓reduceDIte, hdecl] at hchk
        rcases hkind with rfl | rfl | rfl
        · cases hc0 : pref[nr.a0.toNat].sort <;> simp [hc0, allEqSort] at hchk
          rcases hchk with ⟨hc1, rfl⟩
          exact ⟨by omega,
            by omega, (hprefSort _ h0P).symm.trans hc0, (hprefSort _ h1P).symm.trans hc1⟩
        · cases hc0 : pref[nr.a0.toNat].sort <;> cases hc1 : pref[nr.a1.toNat].sort <;> simp [hc0,
            hc1] at hchk
          rcases hchk with ⟨rfl, rfl⟩
          exact ⟨by omega,
            by omega, (hprefSort _ h0P).symm.trans hc0, (hprefSort _ h1P).symm.trans hc1⟩
        · cases hc0 : pref[nr.a0.toNat].sort <;> simp [hc0, allEqSort] at hchk
          rcases hchk with ⟨hc1, rfl⟩
          exact ⟨by omega,
            by omega, (hprefSort _ h0P).symm.trans hc0, (hprefSort _ h1P).symm.trans hc1⟩
      rcases hop2 with h | h | h
      · exact hbin (by rw [h]; rfl) (Or.inl rfl)
      · exact hbin (by rw [h]; rfl) (Or.inr (Or.inl rfl))
      · exact hbin (by rw [h]; rfl) (Or.inr (Or.inr rfl))
    · simp [hs] at hv0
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
private theorem dec_ar_op {nr : NodeRec} {rawAr rawOp : BitVec 32}
    (wantAr : ArityCode) (wantOp : UInt16)
    (harEq : rawAr = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    (hopEq : rawOp = BitVec.ofNat 32 nr.op.toNat)
    (harD : decide (rawAr = BitVec.ofNat 32 wantAr.toUInt16.toNat) = true)
    (hopD : decide (rawOp = BitVec.ofNat 32 wantOp.toNat) = true) :
    nr.ar = wantAr ∧ nr.op = wantOp :=
  ⟨ar_of_bv32 (harEq.symm.trans (of_decide_eq_true harD))
     (by rw [BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (Nat.lt_trans wantAr.toUInt16.toNat_lt (by decide))]),
   u16_of_bv32 (hopEq.symm.trans (of_decide_eq_true hopD))
     (by rw [BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (Nat.lt_trans wantOp.toNat_lt (by decide))])⟩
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
    simpa using rd64_cert_bo hbo hwsPos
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
    dsimp only; rw [h1, rd64_cert_bo hbo (by omega)]; c0call hAux64
    refine ⟨cP, cert, pO, _, hpP, hcF, by rw [h2]; omega, hcertML, ?_⟩
    dsimp only; rw [h2, rd64_cert_bo hbo (by omega)]; c0call hAux64
    refine ⟨cP, cert, pO, _, hpP, hcF, by rw [h3]; omega, hcertML, ?_⟩
    dsimp only; rw [h3, rd64_cert_bo hbo (by omega)]
    let cW := pWs.getD (1 + 3 * jBv.toNat) 0#64; let m0W := pWs.getD (2 + 3 * jBv.toNat) 0#64
    let m1W := pWs.getD (3 + 3 * jBv.toNat) 0#64
    have haLt : aB.toNat < cB.toNat := by omega
    have hsoaML : (array (t := i64) soaPtr aW ⋆ (bytes cP cert ⋆ F)) ml := sep_cast hmL (by ac_rfl)
    obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30 haLt
    c0s; refine wp_st64 soaPtr aB.toNat (by omega) hsoaML (by dsimp [Arg.val]; rw [hidx0]) fun m1
      hm1 => ?_
    c0s; refine wp_st64 soaPtr (cB.toNat + aB.toNat) (by simp [hsoaL]; omega) hm1
      (by dsimp [Arg.val]; rw [hidx1]) fun m2 hm2 => ?_
    c0s; refine wp_st64 soaPtr (2 * cB.toNat + aB.toNat) (by simp [hsoaL]; omega) hm2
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
private theorem vm_off4 {vC : BitVec 64} (hv : vC.toNat < 16) : (((1 : Val i64) + vC) <<<
    (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + vC.toNat) := by
  have h1 : ((1 : Val i64) + vC).toNat = 1 + vC.toNat := bv64_add_toNat
    (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
  change (1 + vC.toNat) * 4 % 2 ^ 64 = _; rw [Nat.mod_eq_of_lt (by omega)]; omega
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
  rw [arr64_eq, show 256 - 8 * 32 = 0 from rfl, region_zero] at hmCarv
  have unStk : ∀ (sW : List (BitVec 64)) (c' m0' m1' : BitVec 64) (m' : Mem 64), sW.length = 32 →
    (array (t := i64) sP sW ⋆ Rmon ⋆ array (t := i64) oP [c', m0', m1']) m' → (bytes iP in0 ⋆ bytes
    cP cert ⋆ bytes wP st.toBytes ⋆
        region sP 256 ⋆ array (t := i64) oP [c', m0', m1'] ⋆ F) m' := by
    intro sW c' m0' m1' m' hL hm'
    have hA : (array64 sP sW ⋆ (Rmon ⋆ array (t := i64) oP [c', m0', m1'])) m' := by
      rw [arr64_eq]; exact sep_cast hm' (by ac_rfl)
    have hB := sep_mono (fun _ h => array64_to_region_len hL (by decide) h) hA
    change (region sP 256 ⋆ _) m' at hB; exact sep_cast hB (by dsimp only [Rmon]; ac_rfl)
  have hmSt0 : (bytes wP st.toBytes ⋆ (array (t := i64) sP stk0 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
    array (t := i64) oP [o0, o1, o2] ⋆ F)) m := sep_cast hmCarv
    (by dsimp only [Rmon0, Rmon]; ac_rfl)
  unfold Func.wp cpc_bv_read_monom_body; c0s; refine wp_load_state_0 hmSt0 rfl ?_; c0s; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0s; rw [hstCert]
  have hmStk0 : (array (t := i64) sP stk0 ⋆ (bytes wP st.toBytes ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
    array (t := i64) oP [o0, o1, o2] ⋆ F)) m := sep_cast hmCarv
    (by dsimp only [Rmon0, Rmon]; ac_rfl)
  c0s; refine wp_st64 sP 0 (by omega) hmStk0 (by dsimp [Arg.val]; simp) fun m0 hm0 => ?_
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
  have hr0L : Q (0#64, ()) ml := hQ 0#64 o0 o1 o2 ml (Or.inl rfl) (unStk sW o0 o1 o2 ml hstkL
    (sep_cast hmL (by dsimp only [Rmon0]; ac_rfl))) (fun h => absurd h (by decide))
  c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
    (fun _ _ m' hm' => by
      subst m'; try dsimp only [Blocks.get]; c0_hstraight; wjz0 hr0L (fun hsp0B => ?_)
      have hsp0 : spB.toNat = 0 := by
        have h := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hsp0B; exact hsp0B); rw [h]; rfl
      have hmOut : (array (t := i64) oP [o0, o1, o2] ⋆ (array (t := i64) sP sW ⋆ Rmon)) ml :=
        sep_cast hmL (by dsimp only [Rmon0]; ac_rfl)
      c0s; refine wp_st64 oP 0 (by simp) hmOut (by dsimp [Arg.val]; simp) fun m1 hm1 => ?_
      c0s; refine wp_st64 oP 1 (by simp) hm1 (by dsimp [Arg.val]; rfl) fun m2 hm2 => ?_
      c0s; refine wp_st64 oP 2 (by simp) hm2 (by dsimp [Arg.val]; rfl) fun m3 hm3 => ?_
      c0fg
      refine hQ 1#64 cBv m0Bv m1Bv m3 (Or.inr rfl) (unStk sW cBv m0Bv m1Bv m3 hstkL (sep_cast hm3
        (by dsimp only [Rmon]; ac_rfl))) fun _ => ⟨hval, fun val hHom => ?_⟩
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
  have hiS : ∀ val : Nat → BitVec w, IsBvHom d w val →
      let env := fun v => val (vmT.getD v 0).toNat
      evalTerm env ⟨cBv, m0Bv, m1Bv⟩ * (evProd val (pTids sW sp1.toNat) * val t32.toNat) = val
        rT.toNat := by
    intro val hHom; have h := hinv val hHom
    rw [show spB.toNat = sp1.toNat + 1 by omega, pTids_succ, evProd_snoc,
      ← htid32Nat] at h
    exact h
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
    have hvo := vm_off4 (vC := vC) (by omega)
    c0_hstep_nobound; c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
    refine ⟨cP, cert, vmO, _, hvmP, hcF, by rw [hvo]; omega, hmCL, ?_⟩; dsimp only; c0_hstraight
    refine wp_jnz_split' (fun hmatchB => ?_) (fun _ => by
      c0f; have hv1 : (vC + 1#64).toNat = vC.toNat + 1 := inc_nat (by omega)
      rcases hmatSt with ⟨h0, hm0E, hm1E⟩ | ⟨_, hvEq, _⟩
      · exact ihV (m0C, m1C, matC, vC + 1#64, ()) ml (by dsimp only; rw [hv1]; omega)
          ⟨rfl, by omega, hvalC, Or.inl ⟨h0, hm0E, hm1E⟩⟩
      · omega)
    have hmatchNat : (auxRd32 (cert.drop vmO) (4 * (1 + vC.toNat))).toNat = t32.toNat := by
      have h := beq_iff_eq.mp (by dsimp [Arg.val] at hmatchB; exact hmatchB)
      have hn := congrArg BitVec.toNat h
      change (auxRd32 cert (vmO + (((1 : Val i64) + vC) <<< (OfNat.ofNat 2 : Nat)).toNat)).toNat = _
        at hn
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
        dsimp [Arg.val] at hv8B
        simpa [liftCmp, CmpOp.evalBool, CmpOp.evalBits, BitVec.ult] using hv8B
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
      obtain ⟨nr, hnr⟩ := nodeRec?_of_lt htLt
      have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
      rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, hLitB, _, _⟩
      have hchSorts := bv_ch_sorts hctx htLt hnr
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
          obtain ⟨har2, hopMul⟩ := dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq hopEq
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
          rw [ha0Eq]; c0s
          c0s; refine wp_st64 sP sp1.toNat (by omega) hmStkL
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
            apply BitVec.eq_of_toNat_eq
            rw [bv64_mul8_toNat_of_lt (by rw [ha]; omega), ha, bv64_ofNat_toNat_of_lt (by omega)]
          c0s; refine wp_st64 sP (sp1.toNat + 1) (by simp [hstkL]; omega) hm1
            (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1_1Mul8) fun m2 hm2 => ?_
          c0f
          have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 := bv64_add_toNat
            (by rw [show (2#64).toNat = 2 from rfl]; omega)
          let stk' := (sW.set sp1.toNat (BitVec.setWidth 64 nr.a0.toBitVec)).set
            (sp1.toNat + 1) (BitVec.setWidth 64 nr.a1.toBitVec)
          obtain ⟨hokN, hevStk⟩ := mon_push2 (d := d) hsp2Le hstkL (Nat.lt_trans h0N htLt)
            (Nat.lt_trans h1N htLt) h0S h1S (fun i hi => hsOk i (by omega))
          refine ih (cBv, m0Bv, m1Bv, sp1 + 2#64, bB - 1#64, ()) m2 hbud1
            ⟨by rw [hsp2Nat]; exact hsp2Le, hvalC, stk', by simp [stk', hstkL],
              sep_cast hm2
                (by dsimp only [Rmon0, Rmon]; ac_rfl),
                  by rw [hsp2Nat]; exact hokN, fun val hHom => ?_⟩
          have hev := ((hHom.2 t32.toNat htLt nr hnr htS).2.2.2.1 har2 hopMul)
          have h0 := hiS val hHom; rw [hev] at h0
          rw [hsp2Nat]; dsimp only [stk'] at hevStk ⊢; rw [hevStk val, ← h0]
        · refine wp_jnz_split' (fun har1B => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
          c0_hstraight
          refine wp_jnz_split' (fun hopNegB => ?_) (fun _ => by c0fg; exact hJnotNeg () ml rfl)
          obtain ⟨har1, hopNeg⟩ := dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq hopEq
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B; exact har1B)
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB; exact hopNegB)
          rcases hchSorts.1 w htS har1 hopNeg with ⟨h0N, h0S⟩; c0_hstraight
          wjz0 hr0L (fun hspLt32B =>
            ?_)
          have hspLt32 : sp1.toNat < 32 := by
            have h : ¬ 32 ≤ sp1.toNat := by
              dsimp [Arg.val] at hspLt32B; simpa [BitVec.ule, sp1] using hspLt32B
            omega
          c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
          rw [ha0Eq]; c0s; refine wp_st64 sP sp1.toNat (by omega) hmStkL
            (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1Mul8) fun m1 hm1 => ?_
          c0f; have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := inc_nat (by omega)
          let stk' := sW.set sp1.toNat (BitVec.setWidth 64 nr.a0.toBitVec)
          refine ih (cBv * 0xFFFFFFFFFFFFFFFF#64, m0Bv, m1Bv, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
            ⟨by rw [hsp1_1]; omega, hvalC, stk', by simp [stk', hstkL],
                sep_cast hm1 (by dsimp only [Rmon0, Rmon]; ac_rfl),
              fun i hi => ?_, fun val hHom => ?_⟩
          · rw [hsp1_1] at hi; dsimp [stk']; by_cases hi0 : i = sp1.toNat
            · subst hi0; rw [getD_set_eq (by omega), bv32_setWidth64_toNat]
              exact ⟨Nat.lt_trans h0N htLt, h0S⟩
            · rw [getD_set_ne hi0]; exact hsOk i (by omega)
          · dsimp only; have hev := ((hHom.2 t32.toNat htLt nr hnr htS).1 har1 hopNeg)
            have h0 := hiS val hHom; dsimp only at h0; rw [hev] at h0
            rw [hsp1_1, pTids_succ, evProd_snoc]; dsimp [stk']
            rw [pTids_congr _ sp1.toNat sp1.toNat _ (Nat.le_refl _), getD_set_eq (by omega),
              bv32_setWidth64_toNat]
            unfold evalTerm at h0 ⊢; dsimp only at h0 ⊢
            rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw), ← h0]
            simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]; rfl
      · refine wp_jnz_split' (fun har4B => ?_) (fun _ => by c0fg; exact hJnotLit () ml rfl)
        c0_hstraight
        refine wp_jnz_split' (fun hopLitB => ?_) (fun _ => by c0fg; exact hJnotLit () ml rfl)
        obtain ⟨har4, hopLit⟩ := dec_ar_op .literal NodeOp.bvLit.toUInt16 harEq hopEq
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har4B; exact har4B)
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopLitB; exact hopLitB)
        have hlB : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode t32.toNat).size := hLitB har4
        c0call hLitBnd; refine ⟨in0, cert, _, hdag, hmDagL, ?_⟩; dsimp only; c0_hstep_nobound
        c0s; refine wp_load_bytes_off 4 rfl (by decide) hmN rfl rlen rlen raw.slice_a1 ?_
        rw [ha1Eq]; c0_hstraight; refine wp_jnz_split'
          (fun ha1_0B => by
            c0f
            have ha1_0 : nr.a1.toNat = 0 := by
              have h := beq_iff_eq.mp (by dsimp [Arg.val] at ha1_0B; exact ha1_0B)
              change nr.a1.toBitVec.toNat = 0; rw [h]; rfl
            refine ih (0#64, m0Bv, m1Bv, sp1, bB - 1#64, ()) ml hbud1
              ⟨by omega, hvalC, sW, hstkL, hmL, fun i hi => hsOk i (by omega),
                fun val hHom => ?_⟩
            have hl0 := (bvLit_ev hHom hw htLt hnr htS har4 hopLit hlB).1 ha1_0
            have h0 := hiS val hHom; dsimp only at h0
            rw [hl0, BitVec.mul_zero, BitVec.mul_zero] at h0
            dsimp only; unfold evalTerm; simp [← h0])
          (fun ha1_ne0B => ?_)
        have ha1Pos : 0 < nr.a1.toNat := Nat.pos_of_ne_zero fun hz =>
          beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at ha1_ne0B; exact ha1_ne0B)
            (BitVec.eq_of_toNat_eq (show nr.a1.toBitVec.toNat = (0#32).toNat from hz))
        c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
        rw [ha0Eq]; c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0f; exact hr0L)
        have ha0LtLits : nr.a0.toNat < (d.litsForNode t32.toNat).size := by omega
        c0s; refine wp_lit64 hLitBase hRd64 hctx ha0LtLits hmDagL hmN ha0Eq ?_; c0f
        let w0Bv := ((d.litsForNode t32.toNat)[nr.a0.toNat]'ha0LtLits).toBitVec
        refine ih (cBv * w0Bv, m0Bv, m1Bv, sp1, bB - 1#64, ()) ml hbud1
          ⟨by omega, hvalC, sW, hstkL, hmL, fun i hi => hsOk i (by omega), fun val hHom => ?_⟩
        have hlv := (bvLit_ev hHom hw htLt hnr htS har4 hopLit hlB).2 ha1Pos ha0LtLits
        have h0 := hiS val hHom; rw [hlv] at h0; unfold evalTerm at h0 ⊢; dsimp only at h0 ⊢
        rw [truncate_mul (validWidth_le64 hw), ← h0]; ac_rfl
    · rw [hmat0] at h1; cases h1
private theorem acc_uncarve {sp0 : BitVec 64} {sW : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem
    64} (hlen : sW.length = 64) (hm : (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256 ⋆ R) m) :
    (region sp0 768 ⋆ R) m := by
  have ha : (array64 sp0 sW ⋆ (region (sp0 + 512#64) 256 ⋆ R)) m := by
    rw [arr64_eq]; exact sep_cast hm (by ac_rfl)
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
  rw [arr64_eq, show BitVec.ofNat 64 (8 * 64) = 512#64 from rfl, show 768 - 8 * 64 = 256 from rfl]
    at hmCarv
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
  refine wp_st64 sp0 0 (by omega) hmStk0 (by dsimp [Arg.val]; simp) fun m0a hm0a => ?_
  c0s; refine wp_st64 sp0 1 (by simp [hstk0L]) hm0a (by dsimp [Arg.val]; rfl) fun m0 hm0 => ?_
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
      exact hJ (aL0, 1#64, _, ()) m0 ⟨by decide, Nat.le_refl _, hacc0Le,
        stkInit, aW0, t0, t1, t2, aL0, by simp [stkInit, hstk0L], hsoa0L,
        sep_cast hmSt_m0
          (by dsimp only [FullMem]; ac_rfl), hok0, fun val _ =>
            by dsimp only [stkInit]; rw [hev0 val]⟩)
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
      c0s; refine wp_st64 (sp0 + 768#64) 3 (by simp) hmTmpL (by dsimp [Arg.val]; rfl) fun m1 hm1 =>
        ?_
      change (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, aB] ⋆ _) m1 at hm1; c0fg
      refine hQ aB tm0 tm1 tm2 aB aW m1 hsoaL (acc_uncarve_all sW aW tm0 tm1 tm2 aB m1 hstkL
        (sep_cast hm1 (by dsimp only [FullMem, Rbase]; ac_rfl))) fun _ => ⟨rfl, haccGe0, haccLeCap,
        fun val hHom => ?_⟩
      have h1 := hinv val hHom; rw [hsp0] at h1
      simpa only [sPairs, evSum, List.range_zero, List.map_nil, List.foldl_nil, BitVec.add_zero]
        using h1)
    (fun Jexit hJexit => ?_)
  refine wp_jnz_split' (fun hspPosB => ?_)
    (fun _ => by c0fg; exact hJexit () ml rfl)
  c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_)
    (fun _ => by c0fg; exact hJexit () ml rfl)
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
    have hvo := vm_off4 (vC := vC) (by omega)
    c0_hstep_nobound; c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
    refine ⟨cP, cert, vmO, _, hvmP, hcF, by rw [hvo]; omega, hmCL, ?_⟩; dsimp only; c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0f; exact ihV (1#32, nvB, ()) ml (by dsimp only; omega) ⟨rfl, Nat.le_refl _⟩)
      (fun _ => by
        c0f; have hv1 : (vC + 1#64).toNat = vC.toNat + 1 := inc_nat (by omega)
        exact ihV (isVarC, vC + 1#64, ()) ml (by dsimp only; rw [hv1]; omega) ⟨rfl, by omega⟩)
  · obtain ⟨nr, hnr⟩ := nodeRec?_of_lt htLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
    have hchSorts := bv_ch_sorts hctx htLt hnr
    have hmBL : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sp0 sW ⋆ region (sp0 + 512#64) 256
      ⋆ bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ region (sp0 +
      800#64) 224 ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆ F)) ml := sep_cast hmL
      (by dsimp only [FullMem]; unfold cpcBufs; simp only [↓reduceIte]; ac_rfl)
    c0call hAddr; refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact htLt, hmBL, ?_⟩
    obtain ⟨Rnode, hmN⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) hmBL
    let raw := rawNodeRec in0 cert t32.toNat
    change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ Rnode) ml at hmN
    let stk1c := ((sW.set (2 * sp1.toNat) (BitVec.setWidth 64 nr.a0.toBitVec)).set
      (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2) (BitVec.setWidth 64 nr.a1.toBitVec)
    have doPush2 : ∀ (tail : Tup Val [i64] → Expr Val Cont [i64]), (∀ (_hsp2Le : sp1.toNat + 2 ≤ 32)
      (_hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2) (m1c : Mem 64), (array (t := i64) sp0 stk1c ⋆
      (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆
      Rbase)) m1c → wp Γ Q X (tail (sp0 + BitVec.ofNat 64 (8 * (2 * sp1.toNat + 3)), ())) m1c) →
      wp Γ Q X (mkP2 sp1 sp0 (rawNodeAddr iP cP in0 cert t32.toNat) scBv
          (BitVec.ult 32 (sp1 + 2)) tail) ml := by
      intro tail htail; unfold mkP2; wjz0f hrFL (fun hsp2B => ?_)
      have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 := bv64_add_toNat
        (by rw [show (2#64).toNat = 2 from rfl]; omega)
      have hsp2Le : sp1.toNat + 2 ≤ 32 := by
        have h : ¬ 32 < (sp1 + 2#64).toNat := by
          dsimp [Arg.val] at hsp2B; simpa [BitVec.ult, sp1] using hsp2B
        omega
      c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
      rw [ha0Eq]; c0s; refine wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
        (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
      c0s; refine wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
        (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1b hm1b => ?_
      obtain ⟨_, hmN1⟩ := refoc_node hdag (by rw [hnbE]; exact htLt) hm1b
      change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ _) m1b at hmN1
      c0s; refine wp_load_bytes_off 4 rfl (by decide) hmN1 rfl rlen rlen raw.slice_a1 ?_
      rw [ha1Eq]; c0s; refine wp_st64 sp0 (2 * sp1.toNat + 2) (by simp [hstkL]; omega) hm1b
        (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh2) fun m1c hm1c => ?_
      c0_hstraight; rw [hsh3]; exact htail hsp2Le hsp2Nat m1c hm1c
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
          c0s; refine wp_st64 (sp0 + 1024#64) aB.toNat (by omega) hmSoa1
            (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx0) fun m2a hm2a => ?_
          let soa1a := aW.set aB.toNat (scBv * cM)
          change (array (t := i64) (sp0 + 1024#64) soa1a ⋆ _) m2a at hm2a
          have hmTmp2a : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64)
            (sp0 + 1024#64) soa1a ⋆ array (t := i64) sp0 sW ⋆ Rbase)) m2a := sep_cast hm2a
            (by ac_rfl)
          c0s; refine wp_ld64 (sp0 + 768#64) 1 (by simp) hmTmp2a (by dsimp [Arg.val]; rfl) ?_; dsimp
            only [List.getElem_cons_succ, List.getElem_cons_zero]
          c0s; refine wp_st64 (sp0 + 1024#64) (cB.toNat + aB.toNat) (by simp [soa1a, hsoaL]; omega)
            hm2a (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx1) fun m2b hm2b => ?_
          let soa1b := soa1a.set (cB.toNat + aB.toNat) m0M
          change (array (t := i64) (sp0 + 1024#64) soa1b ⋆ _) m2b at hm2b
          have hmTmp2b : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64)
            (sp0 + 1024#64) soa1b ⋆ array (t := i64) sp0 sW ⋆ Rbase)) m2b := sep_cast hm2b
            (by ac_rfl)
          c0s; refine wp_ld64 (sp0 + 768#64) 2 (by simp) hmTmp2b (by dsimp [Arg.val]; rfl) ?_; dsimp
            only [List.getElem_cons_succ, List.getElem_cons_zero]
          c0s; refine wp_st64 (sp0 + 1024#64) (2 * cB.toNat + aB.toNat)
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
          obtain ⟨har1, hopNeg⟩ := dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq hopEq
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B; exact har1B)
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB; exact hopNegB)
          rcases hchSorts.1 w htS har1 hopNeg with ⟨h0N, h0S⟩; c0_hstraight; wjz0f hrFL fun hb => ?_
          have hspLt32 : sp1.toNat < 32 := by
            have h : ¬ 32 ≤ sp1.toNat := by dsimp [Arg.val] at hb; simpa [BitVec.ule, sp1] using hb
            omega
          c0s; refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
          rw [ha0Eq]; c0s; refine wp_st64 sp0 (2 * sp1.toNat) (by omega) hmStkL
            (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
          c0s; refine wp_st64 sp0 (2 * sp1.toNat + 1) (by simp [hstkL]; omega) hm1a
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
        obtain ⟨har2, hSb⟩ := dec_ar_op .inline2 NodeOp.bvsub.toUInt16 harEq hopEq
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopSubB; exact hopSubB)
        rcases hchSorts.2 w htS har2 (Or.inr (Or.inl hSb)) with ⟨h0N, h1N, h0S, h1S⟩; c0_hstraight
        refine doPush2 _ fun hsp2Le hsp2Nat m1c hm1c => ?_
        c0s; refine wp_st64 sp0 (2 * sp1.toNat + 3) (by simp [stk1c, hstkL]; omega) hm1c
          (by dsimp only [Arg.val]) fun m1 hm1 => ?_
        c0f; let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
        let stk' := stk1c.set (2 * sp1.toNat + 3) scNeg
        change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
        obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scNeg) hsp2Le hstkL
          (Nat.lt_trans h0N htLt) (Nat.lt_trans h1N htLt) h0S h1S (fun i hi => hsOk i (by omega))
        refine ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1
          ⟨by rw [hsp2Nat]; exact hsp2Le, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3,
            by simp [stk', stk1c, hstkL], hsoaL,
            sep_cast hm1 (by dsimp only [FullMem, Rbase]; ac_rfl),
            by rw [hsp2Nat]; exact hokN, fun val hHom => ?_⟩
        dsimp only; have hev := ((hHom.2 t32.toNat htLt nr hnr htS).2.2.1 har2 hSb)
        have heq := hiS val hHom; dsimp only at heq
        rw [hev, BitVec.sub_eq_add_neg, BitVec.mul_add] at heq
        rw [hsp2Nat]; dsimp only [stk', stk1c, scNeg]; rw [hevStk val, scNeg_mul hw, ← heq]
    · refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
      c0_hstraight
      refine wp_jnz_split' (fun har2B => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
      c0_hstraight
      refine wp_jnz_split' (fun hopAddB => ?_) (fun _ => by c0fg; exact hJnotAdd () ml rfl)
      obtain ⟨har2, hopAdd⟩ := dec_ar_op .inline2 NodeOp.bvadd.toUInt16 harEq hopEq
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopAddB; exact hopAddB)
      rcases hchSorts.2 w htS har2 (Or.inl hopAdd) with ⟨h0N, h1N, h0S, h1S⟩; c0_hstraight
      refine doPush2 _ fun hsp2Le hsp2Nat m1c hm1c => ?_
      c0s; refine wp_st64 sp0 (2 * sp1.toNat + 3) (by simp [stk1c, hstkL]; omega) hm1c
        (by dsimp only [Arg.val]) fun m1 hm1 => ?_
      c0f; let stk' := stk1c.set (2 * sp1.toNat + 3) scBv
      change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
      obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scBv) hsp2Le hstkL
        (Nat.lt_trans h0N htLt) (Nat.lt_trans h1N htLt) h0S h1S (fun i hi => hsOk i (by omega))
      refine ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1
        ⟨by rw [hsp2Nat]; exact hsp2Le, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3,
          by simp [stk', stk1c, hstkL], hsoaL,
          sep_cast hm1 (by dsimp only [FullMem, Rbase]; ac_rfl),
          by rw [hsp2Nat]; exact hokN, fun val hHom => ?_⟩
      dsimp only; have hev := ((hHom.2 t32.toNat htLt nr hnr htS).2.1 har2 hopAdd)
      have heq := hiS val hHom; dsimp only at heq; rw [hev, BitVec.mul_add] at heq
      rw [hsp2Nat]; dsimp only [stk', stk1c]; rw [hevStk val, ← heq]
private theorem ts_app_l (ws1 ws2 : List (BitVec 64)) (cap n : Nat) (h1 : ws1.length = 3 * cap) (hn
    : n ≤ cap) : termsSlice (ws1 ++ ws2) cap 0 n = termsSlice ws1 cap 0 n := by
  unfold termsSlice; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk; unfold termAt
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show k < ws1.length by omega),
    List.getElem?_append_left (show cap + k < ws1.length by omega),
    List.getElem?_append_left (show 2 * cap + k < ws1.length by omega)]
private theorem bv_merge_soa {p : BitVec 64} {cap : Nat} {soa1 soa2 : List (BitVec 64)} {R : Mem 64
    → Prop} {m : Mem 64} (h1 : soa1.length = 3 * cap) (hm : (array (t := i64) p soa1 ⋆ array (t :=
    i64) (p + BitVec.ofNat 64 (24 * cap)) soa2 ⋆ R) m) : (array (t := i64) p (soa1 ++ soa2) ⋆ R) m
    := by
  have happ := array_append (t := i64) p soa1 soa2
  rw [show i64.bytes * soa1.length = 24 * cap by change 8 * _ = _; omega] at happ
  rw [happ]; framecalc using hm
private def SPairM (scr : BitVec 64) (cap : Nat) (t0 t1 t2 t3 : BitVec 64) (s1 s2 : List (BitVec
  64)) (Rem R : Mem 64 → Prop) : Mem 64 → Prop := region scr 768 ⋆ array (t := i64) (scr + 768#64)
  [t0, t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) s1 ⋆ array (t :=
  i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) s2 ⋆ Rem ⋆ R
private def SAllM (scr : BitVec 64) (t0 t1 t2 t3 : BitVec 64) (sAll : List (BitVec 64)) (Rem R : Mem
  64 → Prop) : Mem 64 → Prop := region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0, t1, t2, t3] ⋆
  region (scr + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) sAll ⋆ Rem ⋆ R
private def SUnPair (scr : BitVec 64) (cap : Nat) (Rem R Inv : Mem 64 → Prop) : Prop := ∀ (a b c0 d0
  : BitVec 64) (s1 s2 : List (BitVec 64)) (mx : Mem 64), s1.length = 3 * cap → s2.length = 3 * cap →
  SPairM scr cap a b c0 d0 s1 s2 Rem R mx → Inv mx
private def SUnAll (scr : BitVec 64) (cap : Nat) (Rem R Inv : Mem 64 → Prop) : Prop := ∀ (a b c0 d0
  : BitVec 64) (sAll : List (BitVec 64)) (mx : Mem 64), sAll.length = 6 * cap → SAllM scr a b c0 d0
  sAll Rem R mx → Inv mx
private theorem bv_carve_soa {scr : BitVec 64} {rS swLen cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsF : scr.toNat + rS < 2 ^ 64) (hswR : swLen ≤ rS) (hge : 1088 ≤ swLen) (hsw32 : swLen ≤
    0x40000000) (hcap : cap = (swLen - 1024) / 64) (hm : (region scr rS ⋆ R) m) : scr.toNat + 1024 +
    24 * cap < 2 ^ 64 ∧ (scr + 1024#64).toNat + 24 * cap < 2 ^ 64 ∧ ∃ (t0 t1 t2 t3 : BitVec 64)
    (soa1 soa2 : List (BitVec 64)) (Rem : Mem 64 → Prop), soa1.length = 3 * cap ∧ soa2.length = 3 *
    cap ∧ SPairM scr cap t0 t1 t2 t3 soa1 soa2 Rem R m ∧ SUnPair scr cap Rem R (region scr rS ⋆ R) ∧
    SUnAll scr cap Rem R (region scr rS ⋆ R) := by
  have h48 : 48 * cap ≤ swLen - 1024 := by omega
  have hfit1 : scr.toNat + 1024 + 24 * cap < 2 ^ 64 := by omega
  have hfit2 : (scr + 1024#64).toNat + 24 * cap < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (1024#64).toNat = 1024 from rfl]; omega), show (1024#64).toNat =
      1024 from rfl]; omega
  have hsp0 := region_split_eq (a := scr) (n1 := swLen) (n2 := rS - swLen) (n := rS) (by omega)
    (by omega)
  let TailReg : Mem 64 → Prop := region (scr + BitVec.ofNat 64 swLen) (rS - swLen)
  have hm0 : (region scr swLen ⋆ (TailReg ⋆ R)) m := by
    rw [hsp0] at hm; dsimp only [TailReg]; framecalc using hm
  have hsp1 := region_split_eq (a := scr) (n1 := 768) (n2 := swLen - 768) (n := swLen) (by omega)
    (by omega)
  have hm1 : (region (scr + 768#64) (swLen - 768) ⋆ (region scr 768 ⋆ TailReg ⋆ R)) m := by
    rw [hsp1] at hm0; change (region scr 768 ⋆ region (scr + 768#64) _ ⋆ _) m at hm0
    framecalc using hm0
  obtain ⟨tmpWs, htmpL, hm2⟩ := region_carve_array64_frame (cnt := 4) (by omega) (by omega) hm1
  rcases tmpWs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩ <;> try (simp at htmpL)
  rw [arr64_eq, show scr + 768#64 + BitVec.ofNat 64 (8 * 4) = scr + 800#64 by
    change scr + BitVec.ofNat 64 768 + BitVec.ofNat 64 32 = scr + BitVec.ofNat 64 800
    exact ptr_add_ofNat_assoc scr 768 32] at hm2
  have hsp2 := region_split_eq (a := scr + 800#64) (n1 := 224) (n2 := swLen - 1024) (n := swLen -
    768 - 8 * 4) (by omega) (by omega)
  rw [show scr + 800#64 + BitVec.ofNat 64 224 = scr + 1024#64 by
    change scr + BitVec.ofNat 64 800 + BitVec.ofNat 64 224 = scr + BitVec.ofNat 64 1024
    exact ptr_add_ofNat_assoc scr 800 224] at hsp2
  have hm3 : (region (scr + 1024#64) (swLen - 1024) ⋆ (region scr 768 ⋆ array (t := i64) (scr +
    768#64) [t0, t1, t2, t3] ⋆
        region (scr + 800#64) 224 ⋆ TailReg ⋆ R)) m := by rw [hsp2] at hm2; framecalc using hm2
  obtain ⟨soa1, hsoa1L, hm4⟩ := region_carve_array64_frame (cnt := 3 * cap) (by omega) (by omega)
    hm3
  rw [arr64_eq, show 8 * (3 * cap) = 24 * cap by omega] at hm4
  have hm4' : (region (scr + 1024#64 + BitVec.ofNat 64 (24 * cap)) (swLen - 1024 - 24 * cap) ⋆
    (array (t := i64) (scr + 1024#64) soa1 ⋆ region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0,
    t1, t2, t3] ⋆ region (scr + 800#64) 224 ⋆
        TailReg ⋆ R)) m := by framecalc using hm4
  obtain ⟨soa2, hsoa2L, hm5⟩ := region_carve_array64_frame (cnt := 3 * cap) (by omega) (by omega)
    hm4'
  rw [arr64_eq, show 8 * (3 * cap) = 24 * cap by omega, ptr_add_ofNat_assoc,
    show 24 * cap + 24 * cap = 48 * cap by omega,
    show swLen - 1024 - 24 * cap - 24 * cap = swLen - 1024 - 48 * cap by omega] at hm5
  let Rem : Mem 64 → Prop :=
    region (scr + 1024#64 + BitVec.ofNat 64 (48 * cap)) (swLen - 1024 - 48 * cap) ⋆ TailReg
  have hmergeAll : SUnAll scr cap Rem R (region scr rS ⋆ R) := by
    intro t0' t1' t2' t3' soaAll m' hallL hm'
    have hA : (array64 (scr + 768#64) [t0', t1', t2', t3'] ⋆ (array64 (scr + 1024#64) soaAll ⋆
        (region scr 768 ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ R))) m' := by
      unfold SAllM at hm'; simp only [arr64_eq]; framecalc using hm'
    have hB := sep_mono (fun _ h => array64_to_region_len (n := 4) rfl (by decide) h) hA
    change (region (scr + 768#64) 32 ⋆ _) m' at hB
    have hC : (array64 (scr + 1024#64) soaAll ⋆ (region scr 768 ⋆ region (scr + 768#64) 32 ⋆
        region (scr + 800#64) 224 ⋆ Rem ⋆ R)) m' := by framecalc using hB
    have hD := sep_mono (fun _ h => array64_to_region_len hallL (by omega) h) hC
    change (region (scr + 1024#64) (8 * (6 * cap)) ⋆ _) m' at hD
    rw [show 8 * (6 * cap) = 48 * cap by omega] at hD; dsimp only [Rem] at hD
    have hE : (((region scr 768 ⋆ region (scr + 768#64) 32) ⋆ region (scr + 800#64) 224) ⋆ (region
      (scr + 1024#64) (48 * cap) ⋆ region (scr + 1024#64 + BitVec.ofNat 64 (48 * cap)) (swLen - 1024
      - 48 * cap)) ⋆
        TailReg ⋆ R) m' := by framecalc using hD
    rw [region_merge_of_sum rfl (show 768 + 32 = 800 from rfl) (by decide),
      region_merge_of_sum rfl (show 800 + 224 = 1024 from rfl) (by decide), region_merge_of_sum rfl
        (show 48 * cap + (swLen - 1024 - 48 * cap) = swLen - 1024 by omega) (by omega)] at hE
    have hF : (((region scr 1024 ⋆ region (scr + 1024#64) (swLen - 1024)) ⋆ TailReg) ⋆ R) m' :=
      by framecalc using hE
    rw [region_merge_of_sum rfl (show 1024 + (swLen - 1024) = swLen by omega) (by omega)] at hF
    dsimp only [TailReg] at hF
    rwa [region_merge_of_sum rfl (show swLen + (rS - swLen) = rS by omega) (by omega)] at hF
  refine ⟨hfit1, hfit2, t0, t1, t2, t3, soa1, soa2, Rem, hsoa1L, hsoa2L,
    by unfold SPairM; dsimp only [Rem]; framecalc using hm5, ?_, hmergeAll⟩
  intro t0' t1' t2' t3' soa1' soa2' m' hs1' hs2' hm'
  refine hmergeAll t0' t1' t2' t3' (soa1' ++ soa2') m' (by simp [hs1', hs2']; omega) ?_
  have h1 := bv_merge_soa hs1' (m := m') (R := region scr 768 ⋆ array (t := i64) (scr + 768#64)
    [t0', t1', t2', t3'] ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ R)
    (by unfold SPairM at hm'; framecalc using hm')
  unfold SAllM; framecalc using h1
private theorem pk_nv_cap {lo hi : BitVec 64} (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^ 32) :
    ((lo ||| (hi <<< (OfNat.ofNat 32 : Nat))) &&& 0xFFFFFFFF#64).toNat = lo.toNat ∧ ((lo ||| (hi <<<
    (OfNat.ofNat 32 : Nat))) >>> 32).toNat = hi.toNat := by
  have hor : (lo ||| (hi <<< (OfNat.ofNat 32 : Nat))).toNat = lo.toNat + 2 ^ 32 * hi.toNat :=
    or_shl32 hlo hhi
  constructor
  · rw [BitVec.toNat_and, hor, show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]; omega
private theorem and_ff32 (x : BitVec 64) : (x &&& (255 : Val i64)).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_and, show (255 : Val i64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; omega
private theorem rawSw_nat {wL : BitVec 64} {scrOff : Nat} (hle : scrOff ≤ wL.toNat) : (((wL -
    BitVec.ofNat 64 scrOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)).toNat = ((wL.toNat
    - scrOff) / 8) * 8 := by
  have := wL.isLt; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [bv64_ofNat_toNat_of_lt (by omega)]; exact hle)),
    bv64_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((wL.toNat - scrOff) / 8) * 8 % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
private theorem cap_sw {swB : BitVec 64} (hge : 1088 ≤ swB.toNat) : ((swB - (1024 : Val i64)) >>>
    (OfNat.ofNat 6 : Nat)).toNat = (swB.toNat - 1024) / 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (1024 : Val i64).toNat = 1024 from rfl]; omega)),
    show (1024 : Val i64).toNat = 1024 from rfl]
private theorem bo64_len :
    ∀ (ws : List (BitVec 64)), (bytesOf (t := i64) ws).length = 8 * ws.length
  | [] => rfl
  | w :: rest => by
    change (Int.toBytes 8 w.toInt ++ bytesOf (t := i64) rest).length = 8 * (rest.length + 1)
    rw [List.length_append, Int.toBytes_length, bo64_len rest]; omega
private theorem bo64_app :
    ∀ (xs ys : List (BitVec 64)), bytesOf (t := i64) (xs ++ ys) = bytesOf (t := i64) xs ++ bytesOf
      (t := i64) ys
  | [], _ => rfl
  | w :: rest, ys => by
    change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) (rest ++ ys) = (Int.toBytes 8 w.toInt ++
      bytesOf (t := i64) rest) ++ bytesOf (t := i64) ys
    rw [bo64_app rest ys, List.append_assoc]
private theorem bo64_dt (ws : List (BitVec 64)) (lo cnt : Nat) (hle : lo + cnt ≤ ws.length) :
    bytesOf (t := i64) ((ws.drop lo).take cnt) = ((bytesOf (t := i64) ws).drop (8 * lo)).take (8 *
    cnt) := by
  have hsp : ws = ws.take lo ++ ((ws.drop lo).take cnt ++ ws.drop (lo + cnt)) := by
    have h1 : ws = ws.take lo ++ ws.drop lo := (List.take_append_drop lo ws).symm
    have h2 : ws.drop lo = (ws.drop lo).take cnt ++ (ws.drop lo).drop cnt := (List.take_append_drop
      cnt (ws.drop lo)).symm
    rw [List.drop_drop] at h2; rw [← h2]; exact h1
  conv => rhs; rw [hsp]
  rw [bo64_app, bo64_app]
  have hl1 : (bytesOf (t := i64) (ws.take lo)).length = 8 * lo := by
    rw [bo64_len, List.length_take_of_le (by omega)]
  have hl2 : (bytesOf (t := i64) ((ws.drop lo).take cnt)).length = 8 * cnt := by
    rw [bo64_len, List.length_take_of_le (by simp; omega)]
  rw [List.drop_left' hl1, List.take_left' hl2]
private theorem cert_bo_sub {cert : List UInt8} {off lo hi : Nat} {ws : List (BitVec 64)} (hbo :
    bytesOf (t := i64) ws = (cert.drop off).take (8 * ws.length)) (hlo : lo ≤ hi) (hhi : hi ≤
    ws.length) :
    let sub := (ws.drop lo).take (hi - lo)
sub.length = hi - lo ∧ bytesOf (t := i64) sub = (cert.drop (off + 8 * lo)).take (8 * sub.length) :=
    by
  have hsubL : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨hsubL, ?_⟩
  rw [hsubL, bo64_dt ws lo (hi - lo) (by omega), hbo, List.drop_take, List.take_take,
    List.drop_drop, show min (8 * (hi - lo)) (8 * ws.length - 8 * lo) =
      8 * (hi - lo) by omega]
private theorem arr64_bytes (p : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    array (t := i64) p ws = bytes p (bytesOf (t := i64) ws) := by
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i64) p ws (by change 8 * ws.length ≤ _; omega) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i64) p ws (by change 8 * ws.length ≤ _; omega)
private theorem cert_bp_arr {cP bpPtr : BitVec 64} {cert : List UInt8} {bpOff : Nat} {bpWs : List
    (BitVec 64)} (hfit : cP.toNat + cert.length < 2 ^ 64) (hptr : bpPtr = cP + BitVec.ofNat 64
    bpOff) (hbnd : bpOff + 8 * bpWs.length ≤ cert.length) (hbo : bytesOf (t := i64) bpWs =
    (cert.drop bpOff).take (8 * bpWs.length)) : ∃ Rcert : Mem 64 → Prop, bytes cP cert = (array (t
    := i64) bpPtr bpWs ⋆ Rcert) := by
  have hsp := bytes_slice cP cert bpOff (8 * bpWs.length) hbnd (by omega)
  rw [← hptr, ← hbo, ← arr64_bytes bpPtr bpWs (by omega)] at hsp; exact ⟨_, hsp⟩
private theorem arr64_sp2 (p : BitVec 64) (ws : List (BitVec 64)) (a b c : Nat) (hab : a ≤ b) (hbc :
    b ≤ c) (hc : c ≤ ws.length) (_hfit : 8 * ws.length < 2 ^ 64) : array (t := i64) p ws = (array (t
    := i64) (p + BitVec.ofNat 64 (8 * a)) ((ws.drop a).take (b - a)) ⋆ array (t := i64) (p +
    BitVec.ofNat 64 (8 * b)) ((ws.drop b).take (c - b)) ⋆ (array (t := i64) p (ws.take a) ⋆ array (t
    := i64) (p + BitVec.ofNat 64 (8 * c)) (ws.drop c))) := by
  have hsplit : ws = ws.take a ++ (((ws.drop a).take (b - a) ++
      (ws.drop b).take (c - b)) ++ ws.drop c) := by
    conv => lhs; rw [← List.take_append_drop a ws]
    congr 1; conv => lhs; rw [← List.take_append_drop (b - a) (ws.drop a)]
    rw [List.drop_drop, show a + (b - a) = b by omega]
    conv => lhs; rhs; rw [← List.take_append_drop (c - b) (ws.drop b)]
    rw [List.drop_drop, show b + (c - b) = c by omega, List.append_assoc]
  have hl1 : (ws.take a).length = a := List.length_take_of_le (by omega)
  have hl2 : ((ws.drop a).take (b - a)).length = b - a := by
    rw [List.length_take, List.length_drop]; omega
  have hl3 : ((ws.drop b).take (c - b)).length = c - b := by
    rw [List.length_take, List.length_drop]; omega
  conv => lhs; rw [hsplit]
  rw [array_append, array_append, array_append, List.length_append, hl1, hl2, hl3]
  have ha2 : p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 ((Ty.bytes i64) * (b - a)) = p +
    BitVec.ofNat 64 (8 * b) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (p + BitVec.ofNat 64 ·) (by change 8 * a + 8 * (b - a) = 8 * b; omega)
  have ha3 : p + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 ((Ty.bytes i64) * (b - a + (c - b))) = p
    + BitVec.ofNat 64 (8 * c) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (p + BitVec.ofNat 64 ·) (by change 8 * a + 8 * (b - a + (c - b)) = 8 * c; omega)
  rw [show (Ty.bytes i64) * a = 8 * a from rfl, ha2, ha3]
  funext m; exact propext ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
private theorem poly_pos_el {ws : List (BitVec 64)} {lo hi : Nat} {poly : List BvTerm} (h :
    parsePolyAt ws lo = some (poly, hi)) : lo < ws.length ∧ (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
    hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat ∧ hi ≤ ws.length ∧ parsePolyAt ((ws.drop lo).take (hi
    - lo)) 0 = some (poly, ((ws.drop lo).take (hi - lo)).length) := by
  unfold parsePolyAt at h; by_cases hlt : lo < ws.length
  · simp only [hlt, ↓reduceIte] at h
    by_cases hok : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧ 3 * (ws.getD lo 0#64).toNat ≤ ws.length -
      lo - 1
    · simp only [hok, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hhi : hi = lo + 1 + 3 * (ws.getD lo 0#64).toNat := h.2.symm
      have hhiLe : hi ≤ ws.length := by omega
      have hsubL : ((ws.drop lo).take (hi - lo)).length = hi - lo := by
        rw [List.length_take, List.length_drop]; omega
      have hdtEq : ∀ (pos k m : Nat), pos + 3 * k ≤ m → lo + m ≤ ws.length → decodeTermsAt ((ws.drop
        lo).take m) pos k = decodeTermsAt ws (lo + pos) k := by
        intro pos k; induction k generalizing pos with
        | zero => intros; rfl
        | succ k ih =>
          intro m hm1 hm2; simp only [decodeTermsAt]
          have hg : ∀ o < m, ((ws.drop lo).take m).getD o 0#64 = ws.getD (lo + o) 0#64 := by
            intro o ho; simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ho]
          rw [hg pos (by omega), hg (pos + 1) (by omega), hg (pos + 2) (by omega), ih (pos + 3) m
            (by omega) hm2]; simp [Nat.add_assoc]
      refine ⟨hlt, hok.1, hhi, hhiLe, ?_⟩; unfold parsePolyAt
      have h0lt : 0 < ((ws.drop lo).take (hi - lo)).length := by omega
      have hg0 : ((ws.drop lo).take (hi - lo)).getD 0 0#64 = ws.getD lo 0#64 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 0 < hi - lo by omega)]
      have hok' : (ws.getD lo 0#64).toNat ≤ 0x10000000 ∧
          3 * (ws.getD lo 0#64).toNat ≤ ((ws.drop lo).take (hi - lo)).length - 0 - 1 := by omega
      simp only [h0lt, hg0, hok', and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      rw [hdtEq 1 (ws.getD lo 0#64).toNat (hi - lo) (by omega) (by omega), h.1, hsubL]
      exact ⟨rfl, by omega⟩
    · simp only [hok, ↓reduceIte] at h; cases h
  · simp only [hlt, ↓reduceIte] at h; cases h
private theorem pairs0_el {ws : List (BitVec 64)} {pos endW : Nat} {pairs : List (List BvTerm × List
    BvTerm)} (h : parsePairsAt ws 0 pos = some (pairs, endW)) : pairs = [] ∧ endW = pos := by
  simp only [parsePairsAt, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
private theorem pairsS_el {ws : List (BitVec 64)} {k pos endW : Nat} {pairs : List (List BvTerm ×
    List BvTerm)} (h : parsePairsAt ws (k + 1) pos = some (pairs, endW)) : ∃ a b pos1 pos2 rest,
    parsePolyAt ws pos = some (a, pos1) ∧ parsePolyAt ws pos1 = some (b, pos2) ∧ parsePairsAt ws k
    pos2 = some (rest, endW) ∧ pairs = (a, b) :: rest := by
  simp only [parsePairsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  rcases h with ⟨⟨a, p1⟩, ha, ⟨b, p2⟩, hb, ⟨rest, pe⟩, hr, rfl, rfl⟩
  exact ⟨a, b, p1, p2, rest, ha, hb, hr, rfl⟩
private theorem evSop_app {w : Nat} (env : Nat → BitVec w) (xs ys : List (List BvTerm × List
    BvTerm)) : evalSop env (xs ++ ys) = evalSop env xs + evalSop env ys := by induction xs with
  | nil => simp [evalSop]
  | cons p rest ih => rcases p with ⟨a, b⟩; simp [evalSop, ih, BitVec.add_assoc]
private theorem shl3_nat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) : (x <<< (OfNat.ofNat 3 :
    Nat)).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; change x.toNat * 8 % 2 ^ 64 = 8 * x.toNat
  rw [Nat.mod_eq_of_lt (by omega)]; omega
private theorem shl3_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 3 : Nat)) = BitVec.ofNat 64 (8 * x.toNat) :=
  BitVec.eq_of_toNat_eq ((shl3_nat hx).trans (bv64_ofNat_toNat_of_lt hx).symm)
private theorem mul8_ofNat {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) : (x * (8 : Val i64)) =
    BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : Val i64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
    bv64_ofNat_toNat_of_lt hx]; omega
private theorem pos_step {pos n : BitVec 64} (h : pos.toNat + 1 + 3 * n.toNat < 2 ^ 64) : (pos + (1
    : Val i64) + (3 : Val i64) * n).toNat = pos.toNat + 1 + 3 * n.toNat := by
  have h1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add_toNat
    (by rw [show (1 : Val i64).toNat = 1 from rfl]; omega)
  have h3 : ((3 : Val i64) * n).toNat = 3 * n.toNat := by
    rw [BitVec.toNat_mul, show (3 : Val i64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [bv64_add_toNat (by rw [h1, h3]; omega), h1, h3]
private def WMem (iPtr cPtr wPtr wLen : BitVec 64) (in0 cert : List UInt8) (p : Prob) (c : Cert) (ws
  : CpcWork) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
bytes iPtr in0 ⋆ bytes cPtr cert ⋆ CpcWork.At wPtr wl (wLen.toNat - wl.scratchOff) ws ⋆ F
private def CpcRws (wPtr : BitVec 64) (wl : WorkLayout) (ws : CpcWork) : Mem 64 → Prop := array (t
  := i32) (wPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (wPtr + BitVec.ofNat 64
  wl.scopeOff) ws.scope ⋆ array (t := i32) (wPtr + BitVec.ofNat 64 wl.markOff) ws.mark
private theorem soa_ctx {wfMode : WfMode} {iPtr iL cPtr cL wPtr wLen : BitVec 64} {in0 cert : List
    UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aS : Array SmtSort} {aSy : Array (SymKind ×
    FunSig)} {aN : Array ValidNodeInfo} {ws : CpcWork} (hctx : RawDagCtx wfMode iPtr cPtr in0 cert p
    rom c aS aSy aN) (hwFit : wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL : (computeWorkLayout
    p.header.nNodes.toNat c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state = mkExpectedCpcState
    iPtr iL cPtr cL wPtr wLen p c ws.state.cur_depth) :
    let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
RawDagFramed true iPtr in0 cPtr cert ∧ cPtr.toNat + cert.length < 2 ^ 64 ∧ rawNodeBound true in0
    cert = d.nNodes ∧ wl.scratchOff ≤ wLen.toNat ∧ (wPtr + BitVec.ofNat 64 wl.scratchOff).toNat +
    (wLen.toNat - wl.scratchOff) < 2 ^ 64 ∧ ws.state.in0_ptr = iPtr ∧ ws.state.cert_ptr = cPtr ∧
    ws.state.work_len = wLen ∧ ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by
  dsimp only
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _, _, _,
    _, _, _, _, _⟩
  have hdag : RawDagFramed true iPtr in0 cPtr cert := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, hcF, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have hwp := workLayout_props p.header.nNodes.toNat c.header (Nat.lt_trans htotNBnd (by decide))
  have hsLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ wLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwL
  exact ⟨hdag, hcF,
    by unfold rawNodeBound; dsimp [DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC],
    hsLe, by
      rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_ofNat_toNat_of_lt
        (by omega)]; omega,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl⟩
private def mkPre (wp0 : Val i64) (tail : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64]
  := .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 40, ())) fun p1 => .load i64 (Arg.var p1.fst) fun
  ld0 => .let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 72, ())) fun p2 => .load i64 (Arg.var p2.fst)
  fun ld1 => .let_ (Op.mk (.sub i64) (Arg.var ld0, Arg.var ld1, ())) fun p3 => .let_ (Op.mk (.lshr
  i64) (Arg.var p3.fst, Arg.imm 3, ())) fun p4 => .let_ (Op.mk (.shl i64) (Arg.var p4.fst, Arg.imm
  3, ())) fun p5 => .group (sig := [[i64]]) (fun _ => Blocks.cons (fun q => .let_ (Op.mk (.cmp .ult
  i64 .bool (by decide)) (Arg.var q.fst, Arg.imm 1088, ())) fun c1 => .jnz (Arg.var c1.fst) (.ret
  (Arg.imm 0, ())) (tail q)) Blocks.nil) (fun Jsw => .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
  (Arg.var p5.fst, Arg.imm 1073741824, ())) fun c0 => .jnz (Arg.var c0.fst) (.jump Jsw.fst (Arg.imm
  1073741824, ())) (.jump Jsw.fst (Arg.var p5.fst, ())))
private theorem wp_soa_pre {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {wfMode : WfMode}
    {iPtr iL cPtr cL wPtr wLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c
    : Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {ws :
    CpcWork} {F : Mem 64 → Prop} {tail : Tup Val [i64] → Expr Val Cont [i64]} (hctx : RawDagCtx
    wfMode iPtr cPtr in0 cert p rom c aS aSy aN) (hwFit : wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL :
    (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state =
    mkExpectedCpcState iPtr iL cPtr cL wPtr wLen p c ws.state.cur_depth) (hm : WMem iPtr cPtr wPtr
    wLen in0 cert p c ws F m) (hr0M : Q (0#64, ()) m) (hTail : ∀ (swB : BitVec 64), swB.toNat ≤
    wLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff → swB.toNat ≤
    0x40000000 → 1088 ≤ swB.toNat → wp Γ Q X (tail (swB, ())) m) : wp Γ Q X (mkPre wPtr tail) m :=
    by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header; let rS := wLen.toNat - wl.scratchOff
  obtain ⟨_, _, _, hsLe, _, _, _, hsWL, hsSO⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmSt : (bytes wPtr ws.state.toBytes ⋆ (region (wPtr + BitVec.ofNat 64 wl.scratchOff) rS ⋆
    CpcRws wPtr wl ws ⋆
        bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F)) m := by
    have h1 := hm; unfold WMem at h1; rw [workAt_eq] at h1
    exact sep_cast h1 (by unfold CpcRws; dsimp only [wl, rS]; ac_rfl)
  unfold mkPre; c0s
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  rw [hsWL]; c0s
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  rw [hsSO]; c0_hstraight
  have hrawSw : (((wLen - BitVec.ofNat 64 wl.scratchOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat
    3 : Nat)).toNat = (rS / 8) * 8 := rawSw_nat hsLe
  refine wp_join_state (fun sw : BitVec 64 => (sw, ())) (fun sw m' => m' = m ∧ sw.toNat ≤ rS ∧
    sw.toNat ≤ 0x40000000) (fun _ swB m' ⟨hm', hswR, hsw32⟩ => ?_)
    (fun Jsw hJsw => by
      refine wp_jnz_split'
        (fun hgtB => by
          c0fg
          have h : (0x40000000#64 : BitVec 64).ult (((wLen - BitVec.ofNat 64 wl.scratchOff) >>>
              (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = true := by
            dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hgtB; exact hgtB
          rw [BitVec.ult, decide_eq_true_eq, hrawSw] at h
          exact hJsw 0x40000000#64 m ⟨rfl, by dsimp [rS] at h ⊢; omega, Nat.le_refl _⟩)
        (fun hleB => by
          c0fg
          have h : (0x40000000#64 : BitVec 64).ult (((wLen - BitVec.ofNat 64 wl.scratchOff) >>>
              (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = false := by
            dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hleB; exact hleB
          rw [BitVec.ult, decide_eq_false_iff_not, hrawSw] at h
          exact hJsw _ m ⟨rfl, by rw [hrawSw]; omega, by rw [hrawSw]; exact Nat.le_of_not_lt h⟩))
  subst m'; (try dsimp only [Blocks.get]); c0_hstraight; wjz0 hr0M (fun hswGeB => ?_)
  have hswGe : 1088 ≤ swB.toNat := by
    have h : ¬ swB.toNat < 1088 := by dsimp [Arg.val] at hswGeB; simpa [BitVec.ult] using hswGeB
    omega
  exact hTail swB hswR hsw32 hswGe
private def mkAcc1 (wp0 swB nvVar vmPtr : Val i64) (t1 : Val i32) (tail : Tup Val [i64] → Tup Val
  [i64] → Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] := .let_ (Op.mk (.add i64)
  (Arg.var wp0, Arg.imm 72, ())) fun p0 => .load i64 (Arg.var p0.fst) fun ld => .let_ (Op.mk (.add
  i64) (Arg.var wp0, Arg.var ld, ())) fun pScr => .let_ (Op.mk (.sub i64) (Arg.var swB, Arg.imm
  1024, ())) fun p1 => .let_ (Op.mk (.lshr i64) (Arg.var p1.fst, Arg.imm 6, ())) fun pCap => .let_
  (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var pCap.fst, Arg.imm 0, ())) fun p3 => .jnz (Arg.var
  p3.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var pCap.fst,
  Arg.imm 1073741824, ())) fun p4 => .jnz (Arg.var p4.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk
  (.add i64) (Arg.var pScr.fst, Arg.imm 768, ())) fun p5 => .let_ (Op.mk (.sext 32 64) (Arg.imm 3,
  ())) fun p6 => .let_ (Op.mk (.mul i64) (Arg.var p6.fst, Arg.imm 8, ())) fun p7 => .let_ (Op.mk
  (.add i64) (Arg.var p5.fst, Arg.var p7.fst, ())) fun p8 => .store (t := i64) (Arg.imm 0) (Arg.var
  p8.fst) (.let_ (Op.mk (.shl i64) (Arg.var pCap.fst, Arg.imm 32, ())) fun p9 => .let_ (Op.mk (.or
  i64) (Arg.var nvVar, Arg.var p9.fst, ())) fun p10 => .call (as := [i64, i32, i64, i64, i64, i64])
  (bs := [i64]) "cpc_bv_accum_expr" (Arg.var wp0, Arg.var t1, Arg.imm 1, Arg.var vmPtr, Arg.var
  p10.fst, Arg.var pScr.fst, ()) fun p11 => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var
  p11.fst, Arg.imm 18446744073709551615, ())) fun p12 => .jnz (Arg.var p12.fst) (.ret (Arg.imm 0,
  ())) (tail pScr pCap p11))))
private theorem wp_soa_acc1 {Γ : Env} {Q : Post [i64]} {X : XPost} {mA : Mem 64} (hAcc : Γ.Has
    "cpc_bv_accum_expr" cpcBvAccumExprSpec) {wfMode : WfMode} {iPtr iL cPtr cL wPtr wLen swB vmPtr
    nvAndW : BitVec 64} {t1 : BitVec 32} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c :
    Cert} {aS : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aN : Array ValidNodeInfo} {ws :
    CpcWork} {vmO : Nat} {F : Mem 64 → Prop} {tail : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
    Expr Val Cont [i64]} (hctx : RawDagCtx wfMode iPtr cPtr in0 cert p rom c aS aSy aN) (hwFit :
    wPtr.toNat + wLen.toNat < 2 ^ 64) (hwL : (computeWorkLayout p.header.nNodes.toNat
    c.header).totalBytes ≤ wLen.toNat) (hstEq : ws.state = mkExpectedCpcState iPtr iL cPtr cL wPtr
    wLen p c ws.state.cur_depth) (hw : ValidWidth ((nvAndW >>> 8) &&& 0xFF#64).toNat) (hvmP : vmPtr
    = cPtr + BitVec.ofNat 64 vmO) (hvmO : RawBvpVmapOk ⟨p, c⟩ cert vmO (nvAndW &&& 0xFF#64).toNat
    ((nvAndW >>> 8) &&& 0xFF#64).toNat) (ht1Lt : t1.toNat < (⟨p, c⟩ : DagView).nNodes) (ht1Sort :
    (⟨p, c⟩ : DagView).nodeSortExt t1.toNat = .bv ((nvAndW >>> 8) &&& 0xFF#64).toNat) (hswR :
    swB.toNat ≤ wLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) (hsw32 :
    swB.toNat ≤ 0x40000000) (hswGe : 1088 ≤ swB.toNat) (hmA : WMem iPtr cPtr wPtr wLen in0 cert p c
    ws F mA) (hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m') (hTail :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
    let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
    let Rrest := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert
      ⋆ F
    let Inv := WMem iPtr cPtr wPtr wLen in0 cert p c ws F
0 < cB.toNat → cB.toNat < 2 ^ 30 → scr.toNat + 1024 + 24 * cB.toNat < 2 ^ 64 → (scr + 1024#64).toNat
    + 24 * cB.toNat < 2 ^ 64 → ∀ (r1 t0' t1' t2' al' : BitVec 64) (soa1' soa2 : List (BitVec 64))
    (Rem : Mem 64 → Prop) (m1 : Mem 64), r1 = al' → r1.toNat ≤ cB.toNat → soa1'.length = 3 *
    cB.toNat → soa2.length = 3 * cB.toNat → SUnPair scr cB.toNat Rem Rrest Inv → SUnAll scr cB.toNat
    Rem Rrest Inv → SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1 → (∀ val : Nat →
    BitVec ((nvAndW >>> 8) &&& 0xFF#64).toNat, IsBvHom ⟨p, c⟩ ((nvAndW >>> 8) &&& 0xFF#64).toNat val
    → evalPoly (fun v => val ((auxVmapTids (cert.drop vmO) 0 (nvAndW &&& 0xFF#64).toNat).getD v
    0).toNat) (termsSlice soa1' cB.toNat 0 r1.toNat) = val t1.toNat) → wp Γ Q X (tail (scr, ()) (cB,
    ()) (r1, ())) m1) : wp Γ Q X (mkAcc1 wPtr swB (nvAndW &&& (255 : Val i64)) vmPtr t1 tail) mA :=
    by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let rS := wLen.toNat - wl.scratchOff; let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
  let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let Rrest : Mem 64 → Prop :=
    bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F
  obtain ⟨_, _, _, _, hsF, _, _, _, hsSO⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmUnp : (bytes wPtr ws.state.toBytes ⋆ region scr rS ⋆ CpcRws wPtr wl ws ⋆
      bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F) mA := by
    have h1 := hmA; unfold WMem at h1; rw [workAt_eq] at h1
    exact sep_cast h1 (by unfold CpcRws; dsimp only [scr, wl, rS]; ac_rfl)
  have hmSt : (bytes wPtr ws.state.toBytes ⋆ (region scr rS ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆
    bytes cPtr cert ⋆ F)) mA := sep_cast hmUnp (by ac_rfl)
  have repW : ∀ {m' : Mem 64}, (region scr rS ⋆ Rrest) m' → WMem iPtr cPtr wPtr wLen in0 cert p c ws
    F m' := by
    intro m' hm'; unfold WMem; rw [workAt_eq]
    exact sep_cast hm' (by dsimp only [scr, Rrest, wl, rS]; unfold CpcRws; ac_rfl)
  unfold mkAcc1; c0s
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  rw [hsSO]; c0_hstraight; wjz0 (hr0 mA hmA) (fun hcapNe0B => ?_)
  c0_hstraight; wjz0 (hr0 mA hmA) (fun hcapLt30B => ?_)
  let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
  have hcapEq : cB.toNat = (swB.toNat - 1024) / 64 := cap_sw hswGe
  have hcP : 0 < cB.toNat := Nat.pos_of_ne_zero fun hz =>
    beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at hcapNe0B; exact hcapNe0B) (BitVec.eq_of_toNat_eq
      (show cB.toNat = (0#64).toNat from hz))
  have hc30 : cB.toNat < 2 ^ 30 := by
    have h : ¬ 0x40000000 ≤ cB.toNat := by
      dsimp [Arg.val] at hcapLt30B; simpa [BitVec.ule, cB] using hcapLt30B
    omega
  obtain ⟨hfit1, hfit2, t0, t1v, t2v, t3v, soa1, soa2, Rem, hs1L, hs2L, hmCarv, hUP, hUA⟩ :=
    bv_carve_soa hsF hswR hswGe hsw32 hcapEq (m := mA) (R := Rrest) (sep_cast hmUnp
    (by dsimp only [Rrest]; ac_rfl))
  have hmTmpM : (array (t := i64) (scr + 768#64) [t0, t1v, t2v, t3v] ⋆ (region scr 768 ⋆ region (scr
    + 800#64) 224 ⋆ array (t := i64) (scr + 1024#64) soa1 ⋆ array (t := i64) (scr + 1024#64 +
    BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆ Rem ⋆
        Rrest)) mA := by unfold SPairM at hmCarv; framecalc using hmCarv
  c0s; refine wp_st64 (scr + 768#64) 3 (by simp) hmTmpM (by dsimp [Arg.val, scr]; rfl) fun m0 hm0 =>
    ?_
  change (array (t := i64) (scr + 768#64) [t0, t1v, t2v, 0#64] ⋆ _) m0 at hm0
  let nvB := nvAndW &&& (255 : Val i64)
  have hpk := pk_nv_cap (lo := nvB) (hi := cB) (and_ff32 _) (by omega)
  have hmAcc : (bytes iPtr in0 ⋆ bytes cPtr cert ⋆ bytes wPtr ws.state.toBytes ⋆ region scr 768 ⋆
    array (t := i64) (scr + 768#64) [t0, t1v, t2v, 0#64] ⋆ region (scr + 800#64) 224 ⋆ array (t :=
    i64) (scr + 1024#64) soa1 ⋆ (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat))
    soa2 ⋆ Rem ⋆
        CpcRws wPtr wl ws ⋆ F)) m0 := by dsimp only [Rrest] at hm0; framecalc using hm0
  c0call hAcc
  refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws.state, vmO, w, t0,
    t1v, t2v, 0#64, soa1, _,
    hctx, hstEq, hw, hvmP, by rw [hpk.1]; exact hvmO, ht1Lt, ht1Sort,
    by rw [hpk.2]; exact hcP, by rw [hpk.2]; exact hc30, by rw [hpk.2]; exact hs1L,
    Nat.zero_le _, by rw [hpk.2]; exact hfit1, hmAcc, ?_⟩
  intro r1 t0' t1' t2' al' soa1' m1 hs1' hm1 haOk; rw [hpk.2] at hs1'; dsimp only; c0_hstraight
  have hm1Pair : SPairM scr cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1 := by
    unfold SPairM; dsimp only [Rrest, scr]; framecalc using hm1
  refine wp_jnz_split'
    (fun _ => by c0f; exact hr0 m1 (repW (hUP t0' t1' t2' al' soa1' soa2 m1 hs1' hs2L hm1Pair)))
    (fun hr1NeB => ?_)
  obtain ⟨hr1Al, _, hr1Le, hev1⟩ := haOk (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hr1NeB; exact hr1NeB))
  rw [hpk.2] at hr1Le
  refine hTail hcP hc30 hfit1 hfit2 r1 t0' t1' t2' al' soa1' soa2 Rem m1 hr1Al hr1Le hs1' hs2L (fun
    a b c0 d0 s1 s2 mx h1 h2 hmx => repW (hUP a b c0 d0 s1 s2 mx h1 h2 hmx)) (fun a b c0 d0 sAll mx
    hAll hmx => repW (hUA a b c0 d0 sAll mx hAll hmx)) hm1Pair fun val hHom => ?_
  have h1 := hev1 val hHom; rw [hpk.1, hpk.2] at h1
  dsimp only [nvB] at h1; rw [show (255 : Val i64) = 0xFF#64 from rfl] at h1
  change evalPoly _ (termsSlice soa1' cB.toNat 0 r1.toNat) = evalPoly _ (termsSlice soa1 cB.toNat 0
    0) + (1#64).truncate w * val t1.toNat at h1
  rwa [show termsSlice soa1 cB.toNat 0 0 = [] from rfl, evalPoly_nil, BitVec.zero_add, truncate_one
    (validWidth_pos hw), BitVec.one_mul] at h1
private theorem wp_soa_sz {Γ : Env} {Q : Post [i64]} {X : XPost} {mCur : Mem 64} (hSort : Γ.Has
    "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) {scr soaPtr cB aB mBv
    : BitVec 64} {w : Nat} {t0' t1' t2' al' : BitVec 64} {sC soa2 : List (BitVec 64)} {Rem Rrest
    InvMem : Mem 64 → Prop} (hw : ValidWidth w) (hmE : mBv = widthMask w) (hsoaPtr : soaPtr = scr +
    1024#64) (hc30 : cB.toNat < 2 ^ 30) (haccLe : aB.toNat ≤ cB.toNat) (hsoa1L : sC.length = 3 *
    cB.toNat) (hs2L : soa2.length = 3 * cB.toNat) (hUA : SUnAll scr cB.toNat Rem Rrest InvMem)
    (hmCur : SPairM scr cB.toNat t0' t1' t2' al' sC soa2 Rem Rrest mCur) (hDone : ∀ (rc : BitVec 64)
    (m3 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → InvMem m3 → (rc = 1#64 → ∀ env : Nat → BitVec w,
    evalPoly env (termsSlice sC cB.toNat 0 aB.toNat) = 0#w) → Q (rc, ()) m3) : wp Γ Q X (.call (as
    := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort" (Arg.var soaPtr, Arg.var cB, Arg.var aB, ()) fun
    _ => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_zero" (Arg.var soaPtr,
    Arg.var cB, Arg.var aB, Arg.var mBv, ()) fun r => .ret (Arg.var r.fst, ())) mCur := by
  subst hsoaPtr; unfold SPairM at hmCur
  have hmSort : (array (t := i64) (scr + 1024#64) (sC ++ soa2) ⋆ (region scr 768 ⋆ array (t := i64)
    (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆ Rem ⋆ Rrest)) mCur :=
    bv_merge_soa hsoa1L (by framecalc using hmCur)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨sC ++ soa2, _, hmSort, by simp [hsoa1L, hs2L]; omega, haccLe, hc30, ?_⟩
  intro soaS m3 hsoaSL hperm hm3
  have hsoaSL' : soaS.length = 6 * cB.toNat := by rw [List.length_append] at hsoaSL; omega
  c0call hZero; refine ⟨soaS, w, _, hm3, by omega, haccLe, hc30, hw, hmE, ?_⟩
  intro rc h01 hzeroOk; dsimp only; c0f
  refine hDone rc m3 h01 (hUA t0' t1' t2' al' soaS m3 hsoaSL'
    (by unfold SAllM; framecalc using hm3)) fun hrc1 env => ?_
  have h0 := hzeroOk hrc1 env
  rwa [evalPoly_perm _ hperm, ts_app_l sC soa2 cB.toNat aB.toNat hsoa1L haccLe] at h0
private def mkNSZ (scrV capV accV pPtr maskV : Val i64) : Expr Val Cont [i64] := .let_ (Op.mk (.add
  i64) (Arg.var scrV, Arg.imm 1024, ())) fun p13 => .call (as := [i64, i64, i64, i64]) (bs := [i64])
  "cpc_bv_neg_poly_acc" (Arg.var pPtr, Arg.var p13.fst, Arg.var capV, Arg.var accV, ()) fun p14 =>
  .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p14.fst, Arg.imm 18446744073709551615, ()))
  fun p15 => .jnz (Arg.var p15.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.add i64) (Arg.var scrV,
  Arg.imm 1024, ())) fun p16 => .call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_sort" (Arg.var
  p16.fst, Arg.var capV, Arg.var p14.fst, ()) fun _ => .call (as := [i64, i64, i64, i64]) (bs :=
  [i64]) "bvpoly_check_zero" (Arg.var p16.fst, Arg.var capV, Arg.var p14.fst, Arg.var maskV, ()) fun
  r => .ret (Arg.var r.fst, ()))
private theorem wp_soa_nsz {Γ : Env} {Q : Post [i64]} {X : XPost} {m1 : Mem 64} (hNeg : Γ.Has
    "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec) (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has
    "bvpoly_check_zero" checkZeroSpec) {cPtr pPtr scr cB aB mBv : BitVec 64} {cert : List UInt8} {pO
    w : Nat} {pWs soa1' soa2 : List (BitVec 64)} {poly : List BvTerm} {t0' t1' t2' al' : BitVec 64}
    {Rem RnoC Rrest InvMem : Mem 64 → Prop} (hR : Rrest = (bytes cPtr cert ⋆ RnoC)) (hcF :
    cPtr.toNat + cert.length < 2 ^ 64) (hpP : pPtr = cPtr + BitVec.ofNat 64 pO) (hpB : pO + 8 *
    pWs.length ≤ cert.length) (hbo : bytesOf (t := i64) pWs = (cert.drop pO).take (8 * pWs.length))
    (hparse : parsePolyAt pWs 0 = some (poly, pWs.length)) (hw : ValidWidth w) (hmE : mBv =
    widthMask w) (hcP : 0 < cB.toNat) (hc30 : cB.toNat < 2 ^ 30) (hfit2 : (scr + 1024#64).toNat + 24
    * cB.toNat < 2 ^ 64) (haccLe : aB.toNat ≤ cB.toNat) (hs1' : soa1'.length = 3 * cB.toNat) (hs2L :
    soa2.length = 3 * cB.toNat) (hr0 : ∀ m', InvMem m' → Q (0#64, ()) m') (hUP : SUnPair scr
    cB.toNat Rem Rrest InvMem) (hUA : SUnAll scr cB.toNat Rem Rrest InvMem) (hm1 : SPairM scr
    cB.toNat t0' t1' t2' al' soa1' soa2 Rem Rrest m1) (hDone : ∀ (rc : BitVec 64) (m3 : Mem 64), (rc
    = 0#64 ∨ rc = 1#64) → InvMem m3 → (rc = 1#64 → ∀ env : Nat → BitVec w, evalPoly env (termsSlice
    soa1' cB.toNat 0 aB.toNat) = evalPoly env poly) → Q (rc, ()) m3) : wp Γ Q X (mkNSZ scr cB aB
    pPtr mBv) m1 := by
  unfold mkNSZ; unfold SPairM at hm1; rw [hR] at hm1
  have hmNeg : (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) soa1' ⋆ (region scr 768 ⋆ array
    (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆ region (scr + 800#64) 224 ⋆ array (t := i64)
    (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆
        Rem ⋆ RnoC)) m1 := by framecalc using hm1
  c0call hNeg
  refine ⟨cPtr, cert, pO, pWs, soa1', poly, _, hcF, hpP, hpB, hbo, hparse, hcP, hc30, hs1', haccLe,
    hfit2, hmNeg, ?_⟩
  intro r2 soa1'' m2 hs1'' hm2 hnOk; dsimp only; c0_hstraight
  have hm2P : SPairM scr cB.toNat t0' t1' t2' al' soa1'' soa2 Rem Rrest m2 := by
    unfold SPairM; rw [hR]; framecalc using hm2
  refine wp_jnz_split'
    (fun _ => by c0f; exact hr0 m2 (hUP t0' t1' t2' al' soa1'' soa2 m2 hs1'' hs2L hm2P))
    (fun hr2NeB => ?_)
  obtain ⟨_, hr2Le, hev2⟩ := hnOk (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hr2NeB; exact hr2NeB))
  c0_hstraight
  refine wp_soa_sz hSort hZero hw hmE rfl hc30 hr2Le hs1'' hs2L hUA hm2P fun rc m3 h01 hm3 hzero =>
    hDone rc m3 h01 hm3 fun hrc1 env => ?_
  have h0 := hzero hrc1 env; rw [hev2 w (validWidth_le64 hw)] at h0; exact eq_of_sub0 h0
public theorem cpc_bv_check_poly_match_wp (Γ : Env) (hMask : Γ.Has "bvpoly_width_mask"
    widthMaskSpec) (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero"
    checkZeroSpec) (hAcc : Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec) (hNeg : Γ.Has
    "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec) : ∀ xs m Q X, cpcBvCheckPolyMatchSpec xs m Q X →
    Func.wp Γ cpc_bv_check_poly_match_body xs m Q X := by
  rintro ⟨wPtr, tid, vmPtr, nvAndW, pPtr, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p,
    rom, c, aS, aSy, aN, ws, vmO, pO, pWs, poly, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO, htLt,
    htS, hpP, hpB, hbo, hparse, hm, hQ⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  have hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  obtain ⟨_, hcF, _, _, _, _, _, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  unfold Func.wp cpc_bv_check_poly_match_body
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  c0call hMask; intro mBv hmaskOk; dsimp only; c0_hstraight; wjz0 (hr0 m hm) (fun hmNB => ?_)
  have hmE : mBv = widthMask w := (hmaskOk (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hmNB; exact hmNB))).2
  refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO htLt htS hswR hsw32 hswGe hm hr0 fun hcP
    hc30 _ hfit2 r1 t0' t1' t2' al' soa1' soa2 Rem m1 _ hr1Le hs1' hs2L hUP hUA hm1 hev1 => ?_
  refine wp_soa_nsz hNeg hSort hZero (RnoC := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
    bytes iPtr in0 ⋆ F) (by ac_rfl) hcF hpP hpB hbo hparse hw hmE hcP hc30 hfit2 hr1Le hs1' hs2L hr0
    hUP hUA hm1 fun rc m3 h01 hm3 hok => hQ rc m3 h01 hm3 fun hrc1 val hHom => ?_
  rw [← hev1 val hHom]; exact hok hrc1 _
public theorem cpc_bv_check_diff_eq_wp (Γ : Env) (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero : Γ.Has "bvpoly_check_zero" checkZeroSpec) (hAcc :
    Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec) (hNeg : Γ.Has "cpc_bv_neg_poly_acc"
    cpcBvNegPolyAccSpec) : ∀ xs m Q X, cpcBvCheckDiffEqSpec xs m Q X → Func.wp Γ
    cpc_bv_check_diff_eq_body xs m Q X := by
  rintro ⟨wPtr, t1t2, vmPtr, nvAndW, pPtr, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert,
    p, rom, c, aS, aSy, aN, ws, vmO, pO, pWs, poly, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO,
    ht1Lt, ht2Lt, ht1Sort, ht2Sort, hpP, hpB, hbo, hparse, hm, hQ⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let scr := wPtr + BitVec.ofNat 64 wl.scratchOff; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  have hr0 : ∀ m', WMem iPtr cPtr wPtr wLen in0 cert p c ws F m' → Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  obtain ⟨_, hcF, _, _, _, _, _, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  unfold Func.wp cpc_bv_check_diff_eq_body
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  c0call hMask; intro mBv hmaskOk; dsimp only; c0_hstraight; wjz0 (hr0 m hm) (fun hmNB => ?_)
  have hmE : mBv = widthMask w := (hmaskOk (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hmNB; exact hmNB))).2
  refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO ht1Lt ht1Sort hswR hsw32 hswGe hm hr0
    fun hcP hc30 hfit1 hfit2 r1 t0' t1' t2' al1 soa1' soa2 Rem m1 hr1Al hr1Le hs1' hs2L hUP hUA hm1
    hev1 => ?_
  let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
  have hpk := pk_nv_cap (lo := nvAndW &&& (255 : Val i64)) (hi := cB) (and_ff32 _) (Nat.lt_trans
    hc30 (by decide))
  have hm1Acc : (bytes iPtr in0 ⋆ bytes cPtr cert ⋆ bytes wPtr ws.state.toBytes ⋆ region scr 768 ⋆
    array (t := i64) (scr + 768#64) [t0', t1', t2', al1] ⋆ region (scr + 800#64) 224 ⋆ array (t :=
    i64) (scr + 1024#64) soa1' ⋆ (array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat))
    soa2 ⋆ Rem ⋆
        CpcRws wPtr wl ws ⋆ F)) m1 := by unfold SPairM at hm1; framecalc using hm1
  c0call hAcc
  refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws.state, vmO, w,
    t0', t1', t2', al1, soa1', _,
    hctx, hstEq, hw, hvmP, by rw [hpk.1]; exact hvmO, ht2Lt, ht2Sort,
    by rw [hpk.2]; exact hcP, by rw [hpk.2]; exact hc30, by rw [hpk.2]; exact hs1',
    by rw [hpk.2, ← hr1Al]; exact hr1Le, by rw [hpk.2]; exact hfit1, hm1Acc, ?_⟩
  intro r2 t0'' t1'' t2'' al2 soa1'' m2 hs1'' hm2 hacc2Ok; rw [hpk.2] at hs1''
  dsimp only; c0_hstraight
  have hm2P : SPairM scr cB.toNat t0'' t1'' t2'' al2 soa1'' soa2 Rem (bytes wPtr ws.state.toBytes ⋆
    CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F) m2 :=
    by unfold SPairM; framecalc using hm2
  refine wp_jnz_split'
    (fun _ => by c0f; exact hr0 m2 (hUP t0'' t1'' t2'' al2 soa1'' soa2 m2 hs1'' hs2L hm2P))
    (fun hr2NeB => ?_)
  obtain ⟨_, _, hr2Le, hev2⟩ := hacc2Ok (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hr2NeB; exact hr2NeB))
  rw [hpk.2] at hr2Le
  refine wp_soa_nsz hNeg hSort hZero (RnoC := bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
    bytes iPtr in0 ⋆ F) (by ac_rfl) hcF hpP hpB hbo hparse hw hmE hcP hc30 hfit2 hr2Le hs1'' hs2L
    hr0 hUP hUA hm2P fun rc m4 h01 hm4 hok => hQ rc m4 h01 hm4 fun hrc1 val hHom => ?_
  have h2 := hev2 val hHom; rw [hpk.1, hpk.2, ← hr1Al] at h2
  rw [show (255 : Val i64) = 0xFF#64 from rfl] at h2
  change evalPoly _ (termsSlice soa1'' cB.toNat 0 r2.toNat) = evalPoly _ (termsSlice soa1' cB.toNat
    0 r1.toNat) + (0xFFFFFFFFFFFFFFFF#64).truncate w * val (BitVec.setWidth 32 (t1t2 >>> 32)).toNat
    at h2
  rw [hev1 val hHom, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul, BitVec.one_mul, ←
    BitVec.sub_eq_add_neg] at h2
  rw [← h2]; exact hok hrc1 _
public theorem cpc_bv_check_sop_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hAux64
    : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hMulAcc : Γ.Has "bvpoly_mul_acc" mulAccSpec) (hSort : Γ.Has "bvpoly_sort" sortSpec) (hZero :
    Γ.Has "bvpoly_check_zero" checkZeroSpec) (hAcc : Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec)
    (hMatch : Γ.Has "cpc_bv_check_poly_match" cpcBvCheckPolyMatchSpec) : ∀ xs m Q X,
    cpcBvCheckSopSpec xs m Q X → Func.wp Γ cpc_bv_check_sop_body xs m Q X := by
  rintro ⟨wPtr, tid, vmPtr, nvAndW, bpPtr, pCnt, ⟨⟩⟩ m Q X ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0,
    cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff, endPos, bpWs, prods, F, hctx, hwFit, hwL, hstEq,
    hw, hvmP, hvmO, htLt, htS, hbpPtr, hbpBnd, hbo, hpairs, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let rS := wLen.toNat - wl.scratchOff; let scr := wPtr + BitVec.ofNat 64 wl.scratchOff
  let nVars := (nvAndW &&& 0xFF#64).toNat; let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
  let stW0 := pCnt &&& 0xFFFFFFFF#64; let cntB := pCnt >>> 32
  let InvMem := WMem iPtr cPtr wPtr wLen in0 cert p c ws F
  have hr0 : ∀ m', InvMem m' → Q (0#64, ()) m' := fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h
    => absurd h (by decide))
  obtain ⟨hdag, hcF, hnbE, _, _, hstIn0, hstCert, _, _⟩ := soa_ctx hctx hwFit hwL hstEq
  have hmSt : (bytes wPtr ws.state.toBytes ⋆
      (region scr rS ⋆ CpcRws wPtr wl ws ⋆ bytes iPtr in0 ⋆ bytes cPtr cert ⋆ F)) m := by
    have h1 := hm; rw [workAt_eq] at h1; exact sep_cast h1 (by unfold CpcRws; ac_rfl)
  have hmC : (bytes cPtr cert ⋆ (bytes iPtr in0 ⋆ CpcWork.At wPtr wl rS ws ⋆ F)) m := sep_cast hm
    (by ac_rfl)
  have hmBufs : ∀ {mx}, InvMem mx → (cpcBufs true iPtr in0 cPtr cert ⋆ (CpcWork.At wPtr wl rS ws ⋆
    F)) mx := fun hmx => sep_cast hmx
    (by unfold cpcBufs; simp only [↓reduceIte]; dsimp only [InvMem]; unfold WMem; ac_rfl)
  unfold Func.wp cpc_bv_check_sop_body
  refine wp_soa_pre hctx hwFit hwL hstEq hm (hr0 m hm) fun swB hswR hsw32 hswGe => ?_
  c0call hMask; intro mBv hmaskOk; dsimp only; c0_hstraight; wjz0 (hr0 m hm) (fun hmNB => ?_)
  have hmE : mBv = widthMask w := (hmaskOk (beq_eq_false_iff_ne.mp
    (by dsimp [Arg.val] at hmNB; exact hmNB))).2
  c0_hstraight
  refine wp_join_state (fun _ : Unit => ()) (fun _ mA => InvMem mA) (fun _ _ mA hmA => ?_) (fun Jgen
    hJgen => ?_)
  · (try dsimp only [Blocks.get])
    refine wp_soa_acc1 hAcc hctx hwFit hwL hstEq hw hvmP hvmO htLt htS hswR hsw32 hswGe hmA hr0 fun
      _ hc30 _ _ r0 t0' t1' t2' al' soa1_0 soa2 Rem m1 _ hr0Le hs1_0 hs2L hUP hUA hm1 hev0 => ?_
    let cB := (swB - (1024 : Val i64)) >>> (OfNat.ofNat 6 : Nat)
    let Rloop : Mem 64 → Prop :=
      array (t := i64) (scr + 1024#64 + BitVec.ofNat 64 (24 * cB.toNat)) soa2 ⋆
      region scr 768 ⋆ array (t := i64) (scr + 768#64) [t0', t1', t2', al'] ⋆
      region (scr + 800#64) 224 ⋆ Rem ⋆ bytes wPtr ws.state.toBytes ⋆ CpcRws wPtr wl ws ⋆
      bytes iPtr in0 ⋆ F
    obtain ⟨Rcert, hcertArr⟩ := cert_bp_arr hcF hbpPtr hbpBnd hbo
    let vmT := auxVmapTids (cert.drop vmO) 0 nVars; c0_hstraight
    refine wp_loop_inv (ts := [i64, i64, i64]) (fun (aB, posBv, jBv, ()) ml =>
        jBv.toNat ≤ cntB.toNat ∧ aB.toNat ≤ cB.toNat ∧
        ∃ (done rest : List (List BvTerm × List BvTerm)) (sC : List (BitVec 64)), prods = done ++
          rest ∧ parsePairsAt bpWs (cntB.toNat - jBv.toNat) posBv.toNat = some (rest, endPos) ∧
          sC.length = 3 * cB.toNat ∧ (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) sC ⋆ Rloop)
          ml ∧ ∀ val : Nat → BitVec w, IsBvHom d w val →
            let env := fun v => val (vmT.getD v 0).toNat
            evalPoly env (termsSlice sC cB.toNat 0 aB.toNat) = val tid.toNat - evalSop env done)
      (fun (_, _, jBv, ()) _ => cntB.toNat - jBv.toNat)
      (fun Jl hJl => by
        c0fg
        refine hJl (r0, _, 0#64, ()) m1 ⟨Nat.zero_le _, hr0Le, [], prods, soa1_0, rfl, ?_,
          hs1_0, by unfold SPairM at hm1; dsimp only [Rloop]; framecalc using hm1,
            fun val hHom => ?_⟩
        · change parsePairsAt bpWs (cntB.toNat - 0) (pCnt &&& (4294967295 : Val i64)).toNat = _
          rw [Nat.sub_zero, show (4294967295 : Val i64) = 0xFFFFFFFF#64 from rfl]; exact hpairs
        · dsimp only [evalSop]; rw [BitVec.sub_zero]; exact hev0 val hHom)
      (fun Jl (aB, posBv, jBv, ()) ml ⟨hjLe, haccLe, done, rest, sC, hpEq, hremP, hsoaL, hmL, hevL⟩
        ihL => ?_)
    c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLt : jBv.toNat < cntB.toNat := by
        dsimp [Arg.val] at hjLtB; simpa [BitVec.ult, cntB] using hjLtB
      rw [show cntB.toNat - jBv.toNat = (cntB.toNat - jBv.toNat - 1) + 1 by omega] at hremP
      obtain ⟨a, b, p2N, p3N, rest', haP, hbP, hrP, hrestEq⟩ := pairsS_el hremP
      obtain ⟨hp1Lt, _, hp2Def, hp2Le, haS⟩ := poly_pos_el haP
      obtain ⟨hp2Lt, _, hp3Def, hp3Le, hbS⟩ := poly_pos_el hbP
      have hsh1 := shl3_nat (x := posBv) (by omega)
      have hmCL : (bytes cPtr cert ⋆ (array (t := i64) (scr + 1024#64) sC ⋆ Rloop)) ml := sep_cast
        hmL (by ac_rfl)
      c0call hAux64; refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, by rw [hsh1]; omega, hmCL, ?_⟩
      dsimp only; let n1Bv := auxRd64 cert (bpOff + (posBv <<< (OfNat.ofNat 3 : Nat)).toNat)
      have hn1Eq : n1Bv = bpWs.getD posBv.toNat 0#64 := by
        dsimp only [n1Bv]; rw [hsh1]; exact rd64_cert_bo hbo hp1Lt
      let p2Bv := posBv + (1 : Val i64) + (3 : Val i64) * n1Bv
      have hp2Eq : p2Bv.toNat = p2N := by
        dsimp only [p2Bv]; rw [pos_step (by rw [hn1Eq]; omega), hn1Eq]; omega
      have hsh2 : (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * p2N := by
        rw [shl3_nat (by rw [hp2Eq]; omega), hp2Eq]
      c0call hAux64; refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, by rw [hsh2]; omega, hmCL, ?_⟩
      dsimp only; let n2Bv := auxRd64 cert (bpOff + (p2Bv <<< (OfNat.ofNat 3 : Nat)).toNat)
      have hn2Eq : n2Bv = bpWs.getD p2N 0#64 := by
        dsimp only [n2Bv]; rw [hsh2]; exact rd64_cert_bo hbo hp2Lt
      have hspArr := arr64_sp2 bpPtr bpWs posBv.toNat p2N p3N (by omega) (by omega) hp3Le (by omega)
      have ho1 : bpPtr + posBv * (8 : Val i64) = bpPtr + BitVec.ofNat 64 (8 * posBv.toNat) := by
        rw [mul8_ofNat (by omega)]
      have ho2 : bpPtr + p2Bv * (8 : Val i64) = bpPtr + BitVec.ofNat 64 (8 * p2N) := by
        rw [mul8_ofNat (by rw [hp2Eq]; omega), hp2Eq]
      let ws1 := (bpWs.drop posBv.toNat).take (p2N - posBv.toNat)
      let ws2 := (bpWs.drop p2N).take (p3N - p2N)
      have hmMul : (array (t := i64) (bpPtr + posBv * (8 : Val i64)) ws1 ⋆ array (t := i64) (bpPtr +
        p2Bv * (8 : Val i64)) ws2 ⋆ array (t := i64) (scr + 1024#64) sC ⋆ (array (t := i64) bpPtr
        (bpWs.take posBv.toNat) ⋆ array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * p3N)) (bpWs.drop
        p3N) ⋆ Rcert ⋆
            Rloop)) ml := by
        have h1 := hmL; rw [hcertArr, hspArr] at h1; rw [ho1, ho2]
        dsimp only [ws1, ws2]; framecalc using h1
      c0call hMulAcc
      refine ⟨ws1, ws2, sC, a, b, _, hmMul, haS, hbS,
        by dsimp only [ws1]; rw [List.length_take, List.length_drop]; omega,
        by dsimp only [ws2]; rw [List.length_take, List.length_drop]; omega,
        by dsimp only [cB] at hsoaL ⊢; omega, haccLe, hc30, ?_⟩
      intro rN soaN mN hsoaNL hmN hmOk
      have hmJ : (bytes cPtr cert ⋆ array (t := i64) (scr + 1024#64) soaN ⋆ Rloop) mN := by
        rw [ho1, ho2] at hmN; rw [hcertArr, hspArr]
        dsimp only [ws1, ws2] at hmN; framecalc using hmN
      dsimp only; c0_hstraight; refine wp_jnz_split'
        (fun _ => by
          c0f; exact hr0 mN (hUP t0' t1' t2' al' soaN soa2 mN (by rw [hsoaNL]; exact hsoaL) hs2L
            (by unfold SPairM; dsimp only [Rloop] at hmJ; framecalc using hmJ)))
        (fun hrNNeB => ?_)
      obtain ⟨_, hrNLe, hevN⟩ := hmOk (beq_eq_false_iff_ne.mp
        (by dsimp [Arg.val] at hrNNeB; exact hrNNeB))
      c0f; let p3Bv := p2Bv + (1 : Val i64) + (3 : Val i64) * n2Bv
      have hp3Eq : p3Bv.toNat = p3N := by
        dsimp only [p3Bv]; rw [pos_step (by rw [hp2Eq, hn2Eq]; omega), hp2Eq, hn2Eq]; omega
      have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := inc_nat (by omega)
      refine ihL (rN, p3Bv, jBv + 1#64, ()) mN (by dsimp only; rw [hj1]; omega)
        ⟨by rw [hj1]; omega, hrNLe, done ++ [(a, b)], rest', soaN,
          by rw [hpEq, hrestEq, List.append_assoc]; rfl,
          by rw [hj1, hp3Eq, show cntB.toNat - (jBv.toNat + 1) =
            cntB.toNat - jBv.toNat - 1 by omega]; exact hrP,
          by rw [hsoaNL]; exact hsoaL, hmJ, fun val hHom => ?_⟩
      dsimp only; let env := fun v => val (vmT.getD v 0).toNat
      have hne := hevN w (validWidth_le64 hw) env
      change evalPoly env (termsSlice soaN cB.toNat 0 rN.toNat) = evalPoly env (termsSlice sC
        cB.toNat 0 aB.toNat) + (0xFFFFFFFFFFFFFFFF#64).truncate w * (evalPoly env a * evalPoly env
        b) at hne
      rw [hevL val hHom, truncate_neg_one (validWidth_le64 hw), BitVec.neg_mul, BitVec.one_mul, ←
        BitVec.sub_eq_add_neg] at hne
      rw [hne, evSop_app]; dsimp only [evalSop]
      simp only [BitVec.add_zero, BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl
    · have hjEq : cntB.toNat = jBv.toNat := by
        have h : ¬ jBv.toNat < cntB.toNat := by
          dsimp [Arg.val] at hjGeB; simpa [BitVec.ult, cntB] using hjGeB
        omega
      rw [hjEq, Nat.sub_self] at hremP
      obtain ⟨rfl, _⟩ := pairs0_el hremP; rw [List.append_nil] at hpEq; subst hpEq; c0s
      refine wp_soa_sz hSort hZero hw hmE rfl hc30 haccLe hsoaL hs2L hUA
        (by unfold SPairM; dsimp only [Rloop] at hmL; framecalc using hmL) fun rc m3 h01 hm3 hzero
        => hQ rc m3 h01 hm3 fun hrc1 val hHom => ?_
      have h0 := hzero hrc1 (fun v => val (vmT.getD v 0).toNat)
      rw [hevL val hHom] at h0; exact eq_of_sub0 h0
  · refine wp_jnz_split' (fun hcnt1B => ?_) (fun _ => by c0fg; exact hJgen () m hm)
    have hcnt1 : cntB.toNat = 1 := by
      have h : cntB = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hcnt1B; exact hcnt1B)
      rw [h]; rfl
    c0s; refine wp_load_state_0 hmSt rfl ?_; c0s; rw [hstIn0]
    refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_;
      c0s; rw [hstCert]
    obtain ⟨nr, hnr⟩ := nodeRec?_of_lt htLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, _, _⟩
    have hchSorts := bv_ch_sorts hctx htLt hnr; c0call hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact htLt, hmBufs hm, ?_⟩
    obtain ⟨Rnode, hmN⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) (hmBufs hm)
    let raw := rawNodeRec in0 cert tid.toNat
    change (bytes (rawNodeAddr iPtr cPtr in0 cert tid.toNat) raw.toBytes ⋆ Rnode) m at hmN
    dsimp only; c0_hstep_nobound; c0s
    refine wp_load_bytes_off 8 rfl (by decide) hmN (congrArg (_ + ·) rfl) rlen rlen raw.slice_op_ar
      ?_
    c0_hstraight; refine wp_jnz_split' (fun hopMulB => ?_) (fun _ => by c0f; exact hJgen () m hm)
    have hopArEq : raw.op_ar = (BitVec.ofNat 32 NodeOp.bvmul.toUInt16.toNat ||| 0x20000#32) :=
      of_decide_eq_true (by dsimp [Arg.val] at hopMulB; exact hopMulB)
    obtain ⟨har2, hopMul⟩ := dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq hopEq
      (by rw [hopArEq]; decide) (by rw [hopArEq]; decide)
    rcases hchSorts.2 w htS har2 (Or.inr (Or.inr hopMul)) with ⟨h0T, h1T, h0S, h1S⟩
    have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans h0T htLt
    have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans h1T htLt
    have hpairs1 : parsePairsAt bpWs 1 stW0.toNat = some (prods, endPos) := by
      rw [← hcnt1]; exact hpairs
    obtain ⟨a, b, p2N, p3N, rest0, haP, hbP, hr0P, hpE⟩ := pairsS_el hpairs1
    obtain ⟨rfl, _⟩ := pairs0_el hr0P; obtain ⟨hp1Lt, _, hp2Def, hp2Le, haS⟩ := poly_pos_el haP
    obtain ⟨_, _, _, hp3Le, hbS⟩ := poly_pos_el hbP; let stW := pCnt &&& (4294967295 : Val i64)
    have hstWEq : stW = stW0 := rfl
    have hsh1 : (stW <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * stW0.toNat := by
      rw [hstWEq]; exact shl3_nat (by omega)
    c0call hAux64; refine ⟨cPtr, cert, bpOff, _, hbpPtr, hcF, by rw [hsh1]; omega, hmC, ?_⟩
    dsimp only; let n1Bv := auxRd64 cert (bpOff + (stW <<< (OfNat.ofNat 3 : Nat)).toNat)
    have hn1Eq : n1Bv = bpWs.getD stW0.toNat 0#64 := by
      dsimp only [n1Bv]; rw [hsh1]; exact rd64_cert_bo hbo hp1Lt
    let p2Bv := stW + (1 : Val i64) + (3 : Val i64) * n1Bv
    have hp2Eq : p2Bv.toNat = p2N := by
      dsimp only [p2Bv]; rw [pos_step (by rw [hstWEq, hn1Eq]; omega), hstWEq, hn1Eq]; omega
    obtain ⟨hsub1L, hbo1⟩ := cert_bo_sub hbo (lo := stW0.toNat) (hi := p2N) (by omega) hp2Le
    obtain ⟨hsub2L, hbo2⟩ := cert_bo_sub hbo (lo := p2N) (hi := p3N) (by omega) hp3Le
    c0_hstep_nobound; c0s
    refine wp_load_bytes_zero rfl (by decide) hmN rfl rlen rlen raw.slice_a0 ?_
    rw [ha0Eq]; c0call hMatch
    refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff + 8
      * stW0.toNat, (bpWs.drop stW0.toNat).take (p2N - stW0.toNat), a, F, hctx, hwFit, hwL, hstEq,
      hw, hvmP, hvmO, ha0Lt, h0S,
      by rw [hbpPtr]; change cPtr + _ + (stW0 <<< (OfNat.ofNat 3 : Nat)) = _
         rw [shl3_ofNat (by omega), BitVec.add_assoc, ← BitVec.ofNat_add],
      by rw [hsub1L]; omega, hbo1, haS, hm, ?_⟩
    intro rc1 m1 _ hm1 hok1; dsimp only; c0_hstraight
    refine wp_jnz_split' (fun hrc1B => ?_) (fun _ => by c0f; exact hJgen () m1 hm1)
    have hrc1 : rc1 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc1B; exact hrc1B)
    obtain ⟨_, hmNode1⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) (hmBufs hm1)
    change (bytes (rawNodeAddr iPtr cPtr in0 cert tid.toNat) raw.toBytes ⋆ _) m1 at hmNode1
    c0s; refine wp_load_bytes_off 4 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl) rlen rlen
      raw.slice_a1 ?_
    rw [ha1Eq]; c0call hMatch
    refine ⟨wfMode, iPtr, iL, cPtr, cL, wLen, in0, cert, p, rom, c, aS, aSy, aN, ws, vmO, bpOff + 8
      * p2N, (bpWs.drop p2N).take (p3N - p2N), b, F, hctx, hwFit, hwL, hstEq, hw, hvmP, hvmO, ha1Lt,
      h1S,
      by rw [hbpPtr, shl3_ofNat (by rw [hp2Eq]; omega), hp2Eq, BitVec.add_assoc,
             ← BitVec.ofNat_add],
      by rw [hsub2L]; omega, hbo2, hbS, hm1, ?_⟩
    intro rc2 m2 _ hm2 hok2; dsimp only; c0_hstraight; refine wp_jnz_split'
      (fun hrc2B => by
        c0f; have hrc2 : rc2 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrc2B; exact hrc2B)
        refine hQ 1#64 m2 (Or.inr rfl) hm2 fun _ val hHom => ?_
        have hmul := (hHom.2 tid.toNat htLt nr hnr htS).2.2.2.1 har2 hopMul
        have hk1 : val nr.a0.toNat = evalPoly _ a := hok1 hrc1 val hHom
        have hk2 : val nr.a1.toNat = evalPoly _ b := hok2 hrc2 val hHom
        rw [hpE, hmul, hk1, hk2]; simp [evalSop])
      (fun _ => by c0f; exact hJgen () m2 hm2)
#assert_std3 cpc_bv_neg_poly_acc_wp
#assert_std3 cpc_bv_read_monom_wp
#assert_std3 cpc_bv_accum_expr_wp
#assert_std3 cpc_bv_check_poly_match_wp
#assert_std3 cpc_bv_check_diff_eq_wp
#assert_std3 cpc_bv_check_sop_wp
end
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
