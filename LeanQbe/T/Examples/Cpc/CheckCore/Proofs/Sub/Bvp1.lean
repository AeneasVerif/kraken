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
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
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

local fc_recipe! bvp_gt (e h) := "
  fsteps_straight
  refine wp_jnz_split' (fun $h => ?_) (fun _ => by fsteps_straight; exact $e)"

local fc_recipe! bvp_gt_ (e) := "
  fsteps_straight
  refine wp_jnz_split' (fun _ => ?_) (fun _ => by fsteps_straight; exact $e)"

private theorem bvp_ld_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p nr.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k nr.a0) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a0 hk

private theorem bvp_ld_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p nr.toBytes ⋆ R) m) (ha : a.val = p + 4#64)
    (hk : wp Γ Q X (k nr.a1) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 4 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a1 hk

private theorem bvp_ld_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p nr.toBytes ⋆ R) m) (ha : a.val = p + 8#64)
    (hk : wp Γ Q X (k nr.op_ar) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 8 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_op_ar hk
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {α β : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl
private c0_subexpr_slice! monPrologueSlice from cpc_bv_read_monom_body at []
  cut [kLoop at [to_loop]]
private c0_subexpr_slice! accMainSlice from cpc_bv_accum_expr_body at []
  cut [kT2Eq at [to_loop, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0,
      to_jnz, jnzF, after_call "cpc_node_addr", to_group, entry, to_group, body 0, to_group, entry,
      to_group, body 0, to_group, entry, to_group, body 0, to_group, entry, to_jnz, jnzT],
    kT2Ne at [to_loop, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0,
      to_jnz, jnzF, after_call "cpc_node_addr", to_group, entry, to_group, body 0, to_group, entry,
      to_group, body 0, to_group, entry, to_group, body 0, to_group, entry, to_jnz, jnzF]]
private theorem wp_ld64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64
    → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (8 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i64 a k) m :=
    by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm
private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt_add_r {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem lt_of_add_le {a b c : Nat} (h : a + b ≤ c) (hb : 0 < b) : a < c :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) h
private theorem le_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem bvp_lt_cap3 {a c l : Nat} (h1 : a < c) (h2 : 3 * c ≤ l) :
    a < l ∧ c + a < l ∧ 2 * c + a < l := by
  have hc2 : 2 * c + c = 3 * c := (Nat.succ_mul 2 c).symm
  have h2a : 2 * c + a < l := Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 (2 * c)) (hc2.symm ▸ h2)
  have h1a : c + a < l := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left c (d_true rfl : 0 < 2)) a) h2a
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left a c) h1a, h1a, h2a⟩
private theorem bvp_mul2_lt {i n : Nat} (h : i < n) : 2 * i < 2 * n ∧ 2 * i + 1 < 2 * n := by
  have h1 : 2 * i + 2 ≤ 2 * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  have h2 : 2 * i + 1 < 2 * n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) _) h1
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) h2, h2⟩
private theorem bvp_sub1_lt {b : Nat} (hb : 0 < b) : b - 1 < b := Nat.sub_lt hb (d_true rfl)
private theorem bvp_sub_succ_lt {t j : Nat} (hj : j < t) : t - (j + 1) < t - j :=
  Nat.sub_lt_sub_left hj (Nat.lt_succ_self j)
private theorem bvp_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem bvp_bv64_succ {x : BitVec 64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) hn)
private theorem bvp_lt_of_lt_succ_ne {i n : Nat} (h1 : i < n + 1) (h2 : i ≠ n) : i < n :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) h2
private theorem bvp_mul_comm_ac {w : Nat} (a b c d : BitVec w) :
    a * b * (c * d) = a * (b * c * d) := by
  rw [BitVec.mul_assoc, BitVec.mul_assoc]
private theorem hiMask_lane (k : Nat) (hk : k < 8) :
    ((1#64 <<< (8 * k)) &&& monomHiMask) = 0#64 := by
  match k, hk with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  | n + 8, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 8 n))
private theorem bLane_unit (k j : Nat) (hk : k < 8) (hj : j < 8) : byteLane (1#64 <<< (8 * k)) j =
    if j = k then 1 else 0 := by
  have h1 : ∀ a b : Fin 8, byteLane (1#64 <<< (8 * a.val)) b.val = if b.val = a.val then 1 else 0 :=
    by decide
  exact h1 ⟨k, hk⟩ ⟨j, hj⟩
private theorem evHalf_unit {w : Nat} (k : Nat) (hk : k < 8) (env : Nat → BitVec w) (base : Nat) :
    evalHalf (1#64 <<< (8 * k)) env base = env (base + k) := by
  unfold evalHalf
  rw [bLane_unit k 0 hk (d_true rfl), bLane_unit k 1 hk (d_true rfl),
    bLane_unit k 2 hk (d_true rfl), bLane_unit k 3 hk (d_true rfl),
    bLane_unit k 4 hk (d_true rfl), bLane_unit k 5 hk (d_true rfl),
    bLane_unit k 6 hk (d_true rfl), bLane_unit k 7 hk (d_true rfl)]
  match k, hk with
  | 0, _ => simp [bvPow] | 1, _ => simp [bvPow] | 2, _ => simp [bvPow] | 3, _ => simp [bvPow]
  | 4, _ => simp [bvPow] | 5, _ => simp [bvPow] | 6, _ => simp [bvPow] | 7, _ => simp [bvPow]
  | n + 8, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 8 n))
private theorem evMon_lo {w v : Nat} (hv : v < 8) {m0 m1 : BitVec 64} (hval : monomValid m0 m1) (env
    : Nat → BitVec w) : evalMonom (m0 + (1#64 <<< (8 * v))) m1 env = evalMonom m0 m1 env * env v :=
    by
  have hu : monomValid (1#64 <<< (8 * v)) 0#64 := ⟨hiMask_lane v hv, d_true rfl⟩
  have h1 := evalMonom_add m0 m1 (1#64 <<< (8 * v)) 0#64 hval hu env
  rw [BitVec.add_zero] at h1; rw [h1]; unfold evalMonom
  rw [evHalf_unit v hv env 0, evalHalf_zero, Nat.zero_add, BitVec.mul_one]
private theorem evMon_hi {w v : Nat} (hv1 : 8 ≤ v) (hv2 : v < 16) {m0 m1 : BitVec 64} (hval :
    monomValid m0 m1) (env : Nat → BitVec w) : evalMonom m0 (m1 + (1#64 <<< (8 * (v - 8)))) env =
    evalMonom m0 m1 env * env v := by
  have hvsub : v - 8 < 8 := Nat.sub_lt_left_of_lt_add hv1 hv2
  have hu : monomValid 0#64 (1#64 <<< (8 * (v - 8))) := ⟨d_true rfl, hiMask_lane (v - 8) hvsub⟩
  have h1 := evalMonom_add m0 m1 0#64 (1#64 <<< (8 * (v - 8))) hval hu env
  rw [BitVec.add_zero] at h1; rw [h1]; unfold evalMonom
  rw [evalHalf_zero, evHalf_unit (v - 8) hvsub env 8, Nat.add_sub_of_le hv1, BitVec.one_mul]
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
  rcases bvp_lt_cap3 hlenLt hwsLen with ⟨hl0, hl1, hl2⟩
  have hcapPos : 0 < cap := Nat.lt_of_le_of_lt (Nat.zero_le len) hlenLt
  have hne01 : len ≠ cap + len := Nat.ne_of_lt (Nat.lt_add_of_pos_left hcapPos)
  have hne02 : len ≠ 2 * cap + len :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_left (Nat.mul_pos (d_true rfl) hcapPos))
  have hne12 : cap + len ≠ 2 * cap + len := by
    rw [Nat.two_mul, Nat.add_assoc]; exact Nat.ne_of_lt (Nat.lt_add_of_pos_left hcapPos)
  rw [hsnoc]; congr 1
  · unfold termsSlice; apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    have hkCap : k < cap := Nat.lt_trans hk hlenLt
    have h2c : cap + k < 2 * cap := by rw [Nat.two_mul]; exact Nat.add_lt_add_left hkCap cap
    have hne : ∀ a b, a < b → a ≠ b := fun _ _ => Nat.ne_of_lt
    unfold termAt; rw [Nat.zero_add,
      cpc_getD_set_ne (hne _ _ (Nat.lt_of_lt_of_le hk (Nat.le_add_left len (2 * cap)))),
      cpc_getD_set_ne (hne _ _ (Nat.lt_of_lt_of_le hk (Nat.le_add_left len cap))),
      cpc_getD_set_ne (hne _ _ hk),
      cpc_getD_set_ne (hne _ _ (Nat.lt_of_lt_of_le h2c (Nat.le_add_right (2 * cap) len))),
      cpc_getD_set_ne (hne _ _ (Nat.add_lt_add_left hk cap)),
      cpc_getD_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlenLt (Nat.le_add_right cap k))),
      cpc_getD_set_ne (hne _ _ (Nat.add_lt_add_left hk (2 * cap))),
      cpc_getD_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlenLt cap)
        (Nat.two_mul cap ▸ Nat.le_add_right _ k))),
      cpc_getD_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlenLt
        (Nat.le_trans (Nat.le_mul_of_pos_left cap (d_true rfl : 0 < 2)) (Nat.le_add_right _ k))))]
  · congr 1; unfold termAt
    rw [cpc_getD_set_ne hne02, cpc_getD_set_ne hne01, cpc_getD_set_eq hl0,
      cpc_getD_set_ne hne12, cpc_getD_set_eq ((List.length_set ..).symm ▸ hl1),
      cpc_getD_set_eq (((List.length_set ..).trans (List.length_set ..)).symm ▸ hl2)]
private theorem bv_parsePolyAt_elim {ws : List (BitVec 64)} {poly : List BvTerm}
    (h : parsePolyAt ws 0 = some (poly, ws.length)) :
    0 < ws.length ∧ let nt := (ws.getD 0 0#64).toNat
    nt ≤ 0x10000000 ∧ ws.length = 1 + 3 * nt ∧ poly.length = nt ∧
    ∀ j < nt, poly[j]? = some ⟨ws.getD (1 + 3 * j) 0#64, ws.getD (2 + 3 * j) 0#64,
      ws.getD (3 + 3 * j) 0#64⟩ := by
  unfold parsePolyAt at h
  rcases cpc_ite_else_none_inv h with ⟨hpos, h⟩; dsimp only at h
  rcases Wire.ite_some_elim h with ⟨hok, h⟩
  rcases Prod.mk.inj h with ⟨hpoly, hlen⟩
  have hdtLen : ∀ pos k, (decodeTermsAt ws pos k).length = k := by
    intro pos k; induction k generalizing pos with
    | zero => rfl | succ k ih => simp [decodeTermsAt, ih]
  have hdtGet : ∀ pos k j, j < k → (decodeTermsAt ws pos k)[j]? =
      some ⟨ws.getD (pos + 3 * j) 0#64, ws.getD (pos + 3 * j + 1) 0#64,
        ws.getD (pos + 3 * j + 2) 0#64⟩ := by
    intro pos k; induction k generalizing pos with
    | zero => intro _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ k ih =>
      intro j hj; cases j with
      | zero => simp [decodeTermsAt]
      | succ j =>
        have hstep : pos + 3 + 3 * j = pos + 3 * (j + 1) := by
          rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 3 (3 * j)]
        simp only [decodeTermsAt, List.getElem?_cons_succ,
          ih (pos + 3) j (Nat.lt_of_succ_lt_succ hj),
          hstep]
  refine ⟨hpos, hok.1, hlen.symm, by rw [← hpoly, hdtLen], fun j hj => ?_⟩
  rw [← hpoly, hdtGet 1 _ j hj]
  have h2 : 1 + 3 * j + 1 = 2 + 3 * j := by rw [Nat.add_right_comm]
  have h3 : 1 + 3 * j + 2 = 3 + 3 * j := by rw [Nat.add_right_comm]
  rw [h2, h3]
private theorem litLimbs_le (lits : Array UInt64) :
    ∀ (cnt off : Nat), off + cnt ≤ lits.size → ∃ limbs, extractLitLimbs? lits off cnt = some limbs ∧
      (cnt = 0 → limbs = []) ∧ (0 < cnt → ∀ h : off < lits.size, limbsToNat limbs % 2 ^ 64 =
      (lits[off]'h).toNat)
  | 0, _, _ => ⟨[], rfl, fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, off, hbnd => by
    have hoff : off < lits.size := lt_of_add_le hbnd (Nat.succ_pos k)
    have hrecB : off + 1 + k ≤ lits.size := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hbnd
    rcases litLimbs_le lits k (off + 1) hrecB with ⟨rest, hrec, _, _⟩
    refine ⟨lits[off]'hoff :: rest, ?_, (fun h => by cases h), fun _ _ => ?_⟩
    · unfold extractLitLimbs?; simp [hoff, hrec]
    · unfold limbsToNat; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lits[off]'hoff).toNat_lt]
private theorem vmT_getD {bs : List UInt8} {nVars v : Nat} (hv : v < nVars) : ((auxVmapTids bs 0
    nVars).getD v 0).toNat = (auxRd32 bs (4 * (1 + v))).toNat := by
  unfold auxVmapTids
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv, Option.map_some,
    Option.getD_some, Nat.add_zero, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
private theorem acc_idx3 {cB aB : BitVec 64} (hc30 : cB.toNat < 2 ^ 30) (haccLt : aB.toNat <
    cB.toNat) : aB * 8#64 = BitVec.ofNat 64 (8 * aB.toNat) ∧ (cB + aB) * 8#64 = BitVec.ofNat 64 (8 *
    (cB.toNat + aB.toNat)) ∧ ((cB <<< (OfNat.ofNat 1 : Nat)) + aB) * 8#64 = BitVec.ofNat 64 (8 * (2
    * cB.toNat + aB.toNat)) := by
  have ha30 : aB.toNat < 2 ^ 30 := Nat.lt_trans haccLt hc30
  have h2c : 2 * cB.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hc30 (d_true rfl)) (d_true rfl)
  have hsum1 : cB.toNat + aB.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hc30 ha30) (d_true rfl)
  have hsum2 : 2 * cB.toNat + aB.toNat < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add h2c ha30) (d_true rfl)
  have ha1 : (cB + aB).toNat = cB.toNat + aB.toNat :=
    bv64_add_toNat (Nat.lt_trans hsum1 (d_true rfl))
  have hs : (cB <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * cB.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change cB.toNat * 2 % 2 ^ 64 = _
    rw [Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans h2c (d_true rfl))]
  have ha2 : ((cB <<< (OfNat.ofNat 1 : Nat)) + aB).toNat = 2 * cB.toNat + aB.toNat := by
    rw [bv64_add_toNat (hs.symm ▸ Nat.lt_trans hsum2 (d_true rfl)), hs]
  have h8lt : ∀ n < 2 ^ 32, 8 * n < 2 ^ 64 := fun n hn =>
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (d_true rfl)) (d_true rfl)
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [bv64_mul8_toNat_of_lt (h8lt _ (Nat.lt_trans ha30 (d_true rfl))),
      bv64_ofNat_toNat_of_lt (h8lt _ (Nat.lt_trans ha30 (d_true rfl)))]
  · rw [bv64_mul8_toNat_of_lt (ha1.symm ▸ h8lt _ (Nat.lt_trans hsum1 (d_true rfl))), ha1,
      bv64_ofNat_toNat_of_lt (h8lt _ (Nat.lt_trans hsum1 (d_true rfl)))]
  · rw [bv64_mul8_toNat_of_lt (ha2.symm ▸ h8lt _ hsum2), ha2, bv64_ofNat_toNat_of_lt (h8lt _ hsum2)]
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
  have hcertM0 : (bytes cP cert ⋆ (array (t := i64) soaPtr aW0 ⋆ F)) m := by fperm hm
  unfold Func.wp cpc_bv_neg_poly_acc_body; fsteps_straight; c0_hcall hAux64
  refine ⟨cP, cert, pO, _, hpP, hcF,
    by rw [show (0 : Val i64).toNat = 0 from rfl, Nat.add_zero]
       exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hwsPos) pO) hpB, hcertM0, ?_⟩
  dsimp only
  have hrd0 : auxRd64 cert (pO + (0 : Val i64).toNat) = pWs.getD 0 0#64 := by
    simpa using bvp_rd64_cert_bo hbo hwsPos
  rw [hrd0]
  fguard_ok (hretF aW0 m hsoa0L hm)
  fguard_ok (hretF aW0 m hsoa0L hm) => hleRemB
  have hntLeRem : nt ≤ cB.toNat - acc0Bv.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hacc0Le)] at hleRemB; exact hleRemB
  have haccNtLe : acc0Bv.toNat + nt ≤ cB.toNat :=
    Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hacc0Le hntLeRem
  fsteps_straight
  refine wp_loop_inv (ts := [i64, i64]) (fun p ml =>
      p.2.1.toNat ≤ nt ∧ p.1.toNat = acc0Bv.toNat + p.2.1.toNat ∧
      ∃ aW : List (BitVec 64), aW.length = 3 * cB.toNat ∧ (bytes cP cert ⋆ array (t := i64) soaPtr
        aW ⋆ F) ml ∧ ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w), evalPoly env (termsSlice aW
        cB.toNat 0 p.1.toNat) = evalPoly env (termsSlice aW0 cB.toNat 0 acc0Bv.toNat) + evalPoly env
        ((poly.take p.2.1.toNat).map fun t => ⟨0#64 - t.coeff, t.m0, t.m1⟩))
    (fun p _ => nt - p.2.1.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ (acc0Bv, 0#64, ()) m ⟨Nat.zero_le _, by simp, aW0, hsoa0L, hm,
        fun _ _ _ => by simp [evalPoly]⟩)
    (fun J p ml hInv ih => ?_)
  rcases p with ⟨aB, jBv, ⟨⟩⟩
  rcases hInv with ⟨hjLe, haccEq, aW, hsoaL, hmL, hevI⟩
  fsteps_straight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
  · have hjLt : jBv.toNat < nt := by dsimp [Arg.val] at hjLtB; simpa [BitVec.ult, nt] using hjLtB
    have hjMax : jBv.toNat < 0x10000000 := Nat.lt_of_lt_of_le hjLt hntMax
    have hcertML : (bytes cP cert ⋆ (array (t := i64) soaPtr aW ⋆ F)) ml := by fperm hmL
    have hoff : ∀ (d : Val i64), d.toNat ≤ 3 → (((d + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 :
      Nat)).toNat) = 8 * (d.toNat + 3 * jBv.toNat) := by
      intro d hd
      have h3j : 3 * jBv.toNat < 0x30000000 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hjMax (d_true rfl)) (d_true rfl)
      have hmul : ((3 : Val i64) * jBv).toNat = 3 * jBv.toNat := by
        rw [BitVec.toNat_mul, show (3 : Val i64).toNat = 3 from rfl]
        exact Nat.mod_eq_of_lt (Nat.lt_trans h3j (d_true rfl))
      have hsum : d.toNat + 3 * jBv.toNat < 0x30000004 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hd h3j) (d_true rfl)
      have hadd : (d + (3 : Val i64) * jBv).toNat = d.toNat + 3 * jBv.toNat := by
        rw [BitVec.toNat_add, hmul]; exact Nat.mod_eq_of_lt (Nat.lt_trans hsum (d_true rfl))
      rw [BitVec.toNat_shiftLeft, hadd, Nat.shiftLeft_eq]
      change (d.toNat + 3 * jBv.toNat) * 8 % 2 ^ 64 = _
      rw [Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hsum (d_true rfl)) (d_true rfl))]
    have h1 : (((1 : Val i64) + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * (1 + 3 *
      jBv.toNat) := hoff (1 : Val i64) (d_true rfl)
    have h2 : (((2 : Val i64) + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * (2 + 3 *
      jBv.toNat) := hoff (2 : Val i64) (d_true rfl)
    have h3 : (((3 : Val i64) + (3 : Val i64) * jBv) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * (3 + 3 *
      jBv.toNat) := hoff (3 : Val i64) (d_true rfl)
    have h3j1 : 3 * jBv.toNat + 3 ≤ 3 * nt := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hjLt)
    have hj3Lt : 3 + 3 * jBv.toNat < pWs.length := by
      rw [hwsLen', Nat.add_comm 3 (3 * jBv.toNat), Nat.add_comm 1 (3 * nt)]
      exact Nat.lt_of_le_of_lt h3j1 (Nat.lt_succ_self _)
    have hj2Lt : 2 + 3 * jBv.toNat < pWs.length :=
      Nat.lt_trans (Nat.add_lt_add_right (d_true rfl : 2 < 3) _) hj3Lt
    have hj1Lt : 1 + 3 * jBv.toNat < pWs.length :=
      Nat.lt_trans (Nat.add_lt_add_right (d_true rfl : 1 < 2) _) hj2Lt
    have hboOf : ∀ k < pWs.length, pO + 8 * k + 8 ≤ cert.length := fun k hk => by
      rw [Nat.add_assoc, ← Nat.mul_succ]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hk)) pO) hpB
    fsteps_straight; c0_hcall hAux64
    refine ⟨cP, cert, pO, _, hpP, hcF, h1.symm ▸ hboOf _ hj1Lt, hcertML, ?_⟩
    dsimp only; rw [h1, bvp_rd64_cert_bo hbo hj1Lt]; fsteps_straight; c0_hcall hAux64
    refine ⟨cP, cert, pO, _, hpP, hcF, h2.symm ▸ hboOf _ hj2Lt, hcertML, ?_⟩
    dsimp only; rw [h2, bvp_rd64_cert_bo hbo hj2Lt]; fsteps_straight; c0_hcall hAux64
    refine ⟨cP, cert, pO, _, hpP, hcF, h3.symm ▸ hboOf _ hj3Lt, hcertML, ?_⟩
    dsimp only; rw [h3, bvp_rd64_cert_bo hbo hj3Lt]
    let cW := pWs.getD (1 + 3 * jBv.toNat) 0#64; let m0W := pWs.getD (2 + 3 * jBv.toNat) 0#64
    let m1W := pWs.getD (3 + 3 * jBv.toNat) 0#64
    have haLt : aB.toNat < cB.toNat :=
      haccEq.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) haccNtLe
    rcases bvp_lt_cap3 haLt (Nat.le_of_eq hsoaL.symm) with ⟨hl0, hl1, hl2⟩
    have hsoaML : (array (t := i64) soaPtr aW ⋆ (bytes cP cert ⋆ F)) ml := by fperm hmL
    obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30 haLt
    fsteps_straight
    refine bvp_wp_st64 soaPtr aB.toNat hl0 hsoaML (by dsimp [Arg.val]; rw [hidx0]) fun m1 hm1 => ?_
    fsteps_straight
    refine bvp_wp_st64 soaPtr (cB.toNat + aB.toNat) ((List.length_set ..).symm ▸ hl1) hm1
      (by dsimp [Arg.val]; rw [hidx1]) fun m2 hm2 => ?_
    fsteps_straight
    refine bvp_wp_st64 soaPtr (2 * cB.toNat + aB.toNat)
      (((List.length_set ..).trans (List.length_set ..)).symm ▸ hl2) hm2
      (by dsimp [Arg.val]; rw [hidx2]) fun m3 hm3 => ?_
    fsteps_straight
    have hacc1 : (aB + 1#64).toNat = aB.toNat + 1 :=
      bvp_bv64_succ (Nat.lt_trans haLt hc30) (d_true rfl)
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 :=
      bvp_bv64_succ hjMax (d_true rfl)
    have htk : poly.take (jBv.toNat + 1) = poly.take jBv.toNat ++ [⟨cW, m0W, m1W⟩] := by
      rw [List.take_add_one (l := poly) (i := jBv.toNat), hpolyGet jBv.toNat hjLt]; rfl
    let soa' := ((aW.set aB.toNat (0#64 - cW)).set
      (cB.toNat + aB.toNat) m0W).set (2 * cB.toNat + aB.toNat) m1W
    change (array (t := i64) soaPtr soa' ⋆ _) m3 at hm3
    refine ih (aB + 1#64, jBv + 1#64, ()) m3 (by dsimp only; rw [hj1]; exact bvp_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ Nat.succ_le_of_lt hjLt, by rw [hacc1, hj1, haccEq, Nat.add_assoc], soa',
        by simp [soa', hsoaL], (by fperm hm3), fun w hw env => ?_⟩
    rw [hacc1, hj1]; dsimp only [soa']
    rw [ts_wr_snoc aW cB.toNat aB.toNat (0#64 - cW) m0W m1W haLt (hsoaL.symm ▸ Nat.le_refl _),
      evalPoly_snoc, hevI w hw env, htk, List.map_append, List.map_singleton, evalPoly_snoc,
      BitVec.add_assoc]
  · have hjEq : jBv.toNat = nt :=
      bvp_eq_of_le_not_lt hjLe (by dsimp [Arg.val] at hjGeB; simpa [BitVec.ult, nt] using hjGeB)
    fsteps_straight
    refine hQ aB aW ml hsoaL hmL fun _ => ⟨haccEq.symm ▸ Nat.le_add_right _ _,
      haccEq.symm ▸ hjEq.symm ▸ haccNtLe, fun w hw env => ?_⟩
    rw [hevI w hw env, hjEq.trans hpolyLen'.symm, List.take_length,
      evPoly_neg hw env poly, ← BitVec.sub_eq_add_neg]
private noncomputable def evProd {w : Nat} (val : Nat → BitVec w) (stk : List Nat) : BitVec w :=
  stk.foldl (fun p t => p * val t) 1#w
private theorem evProd_snoc {w : Nat} (val : Nat → BitVec w) (stk : List Nat) (t : Nat) : evProd val
    (stk ++ [t]) = evProd val stk * val t := by simp [evProd, List.foldl_append]
private noncomputable def evSum {w : Nat} (val : Nat → BitVec w) (stk : List (Nat × BitVec 64)) :
    BitVec w :=
  stk.foldl (fun s p => s + p.2.truncate w * val p.1) 0#w
private theorem evSum_snoc {w : Nat} (val : Nat → BitVec w) (stk : List (Nat × BitVec 64)) (t : Nat)
    (sc : BitVec 64) : evSum val (stk ++ [(t, sc)]) = evSum val stk + sc.truncate w * val t := by
  simp [evSum, List.foldl_append]
private noncomputable def pTids (sW : List (BitVec 64)) (sp : Nat) : List Nat :=
  (List.range sp).map fun i => (sW.getD i 0#64).toNat
private theorem pTids_succ (sW : List (BitVec 64)) (n : Nat) : pTids sW (n + 1) = pTids sW n ++
    [(sW.getD n 0#64).toNat] := by simp [pTids, List.range_succ]
private theorem pTids_congr (sW : List (BitVec 64)) (n k : Nat) (v : BitVec 64) (hk : n ≤ k) : pTids
    (sW.set k v) n = pTids sW n := by
  unfold pTids; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hk))]
private noncomputable def sPairs (sW : List (BitVec 64)) (sp : Nat) : List (Nat × BitVec 64) :=
  (List.range sp).map fun i => ((sW.getD (2 * i) 0#64).toNat, sW.getD (2 * i + 1) 0#64)
private theorem sPairs_succ (sW : List (BitVec 64)) (n : Nat) : sPairs sW (n + 1) = sPairs sW n ++
    [((sW.getD (2 * n) 0#64).toNat, sW.getD (2 * n + 1) 0#64)] := by simp [sPairs, List.range_succ]
private theorem sPairs_congr (sW : List (BitVec 64)) (n k : Nat) (v : BitVec 64) (hk : 2 * n ≤ k) :
    sPairs (sW.set k v) n = sPairs sW n := by
  unfold sPairs; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  rcases bvp_mul2_lt hi with ⟨h0, h1⟩
  rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le h0 hk)),
    cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 hk))]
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
  c0_hcall hLitBase
  refine ⟨in0, cert, R, hdag, hm, ?_⟩; dsimp only
  refine bvp_ld_a0 hmN rfl ?_
  rw [ha0Eq]; fsteps_straight; rw [← hpHdr, ← hcHdr, ← hnP]
  have rdLit : ∀ (bPtr : BitVec 64) (bs : List UInt8) (off : Nat) (F' : Mem 64 → Prop), bPtr.toNat +
    bs.length < 2 ^ 64 → off + 8 * (a0Bv.toNat + 1) ≤ bs.length → u64AtByteOff bs off a0Bv.toNat =
    (((⟨p, c⟩ : DagView).litsForNode tidBv.toNat)[a0Bv.toNat]'hidx).toBitVec → (bytes bPtr bs ⋆ F')
    m → wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_rd_u64"
        (Arg.var (bPtr + BitVec.ofNat 64 off), Arg.var (BitVec.setWidth 64 a0Bv), ()) k) m := by
    intro bPtr bs off F' hfit hbnd hval hmB; fsteps_straight; c0_hcall hRd64
    refine ⟨bPtr, bs, off, _, rfl, hfit, by
      rw [bv32_setWidth64_toNat, Nat.add_assoc, ← Nat.mul_succ]; exact hbnd, hmB, ?_⟩
    dsimp only; rwa [bv32_setWidth64_toNat, hval]
  by_cases hltP : tidBv.toNat < p.nodes.size
  · simp only [hltP, ↓reduceIte]
    have hidxP : a0Bv.toNat < p.lits.size := by simpa [DagView.litsForNode, hltP] using hidx
    rcases prob_lit_eq_u64AtByteOff hsp hidxP with ⟨hbndP, hvalP⟩
    exact rdLit iP in0 p.header.layout.litOff (bytes cP cert ⋆ R) hin0Fit hbndP ((congrArg
      UInt64.toBitVec hvalP).symm.trans (by simp [DagView.litsForNode, hltP])) (by fperm hm)
  · simp only [hltP, ↓reduceIte]
    have hidxC : a0Bv.toNat < c.litsX.size := by simpa [DagView.litsForNode, hltP] using hidx
    rcases cert_litX_eq_u64AtByteOff hdc hidxC with ⟨hbndC, hvalC⟩
    exact rdLit cP cert c.header.layout.litXOff (bytes iP in0 ⋆ R) hcF hbndC ((congrArg
      UInt64.toBitVec hvalC).symm.trans (by simp [DagView.litsForNode, hltP])) (by fperm hm)
private theorem vshl_lo {vC : BitVec 64} (hv8 : vC.toNat < 8) : ((1 : Val i64) <<< ((vC <<<
    (OfNat.ofNat 3 : Nat)).toNat % 64)) = (1#64 <<< (8 * vC.toNat)) := by
  have h8 : 8 * vC.toNat < 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv8 (d_true rfl)) (d_true rfl)
  have he : (vC <<< (OfNat.ofNat 3 : Nat)).toNat % 64 = 8 * vC.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; change (vC.toNat * 8 % 2 ^ 64) % 64 = _
    rw [Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans h8 (d_true rfl)), Nat.mod_eq_of_lt h8]
  rw [he]; rfl
private theorem vshl_hi {vC : BitVec 64} (hv8 : 8 ≤ vC.toNat) (hv16 : vC.toNat < 16) : ((1 : Val
    i64) <<< (((vC - (8 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat % 64)) = (1#64 <<< (8 *
    (vC.toNat - 8))) := by
  have hsubLt : vC.toNat - 8 < 8 := Nat.sub_lt_left_of_lt_add hv8 hv16
  have h8 : 8 * (vC.toNat - 8) < 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsubLt (d_true rfl)) (d_true rfl)
  have hsub : (vC - (8 : Val i64)).toNat = vC.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (8 : Val i64).toNat = 8 from rfl]; exact hv8)),
      show (8 : Val i64).toNat = 8 from rfl]
  have he : ((vC - (8 : Val i64)) <<< (OfNat.ofNat 3 : Nat)).toNat % 64 = 8 * (vC.toNat - 8) := by
    rw [BitVec.toNat_shiftLeft, hsub, Nat.shiftLeft_eq]
    change ((vC.toNat - 8) * 8 % 2 ^ 64) % 64 = _
    rw [Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans h8 (d_true rfl)), Nat.mod_eq_of_lt h8]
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
  have hsp1Lt : sp + 1 < sW.length :=
    hstkL.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) sp) hsp2
  have hspLt : sp < sW.length := Nat.lt_trans (Nat.lt_succ_self sp) hsp1Lt
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi1 : i = sp + 1
    · subst hi1; rw [cpc_getD_set_eq ((List.length_set ..).symm ▸ hsp1Lt), bv32_setWidth64_toNat]
      exact ⟨ha1Lt, h1S⟩
    · rw [cpc_getD_set_ne hi1]; by_cases hi0 : i = sp
      · subst hi0; rw [cpc_getD_set_eq hspLt, bv32_setWidth64_toNat]; exact ⟨ha0Lt, h0S⟩
      · rw [cpc_getD_set_ne hi0]
        exact hsOk i (bvp_lt_of_lt_succ_ne (bvp_lt_of_lt_succ_ne hi hi1) hi0)
  · rw [pTids_succ, pTids_succ, evProd_snoc, evProd_snoc]; dsimp [stk']
    rw [pTids_congr _ sp (sp + 1) _ (Nat.le_succ sp), pTids_congr _ sp sp _ (Nat.le_refl _),
      cpc_getD_set_eq ((List.length_set ..).symm ▸ hsp1Lt),
      cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_succ_self sp)), cpc_getD_set_eq hspLt,
      bv32_setWidth64_toNat, bv32_setWidth64_toNat, UInt32.toNat_toBitVec,
      UInt32.toNat_toBitVec, BitVec.mul_assoc]
private theorem pop_sp {spB bB : BitVec 64} (hspB : (0#64).ult spB = true) (hbudB : (0#64).ult bB =
    true) : 0 < spB.toNat ∧ 0 < bB.toNat ∧ (spB - 1#64).toNat = spB.toNat - 1 ∧ (bB - 1#64).toNat <
    bB.toNat := by
  have h1 : 0 < spB.toNat := by simpa [BitVec.ult] using hspB
  have h2 : 0 < bB.toNat := by simpa [BitVec.ult] using hbudB
  exact ⟨h1, h2,
    by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ spB.toNat from h1))]; rfl,
    by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64).toNat ≤ bB.toNat from h2))]
       exact bvp_sub1_lt h2⟩
private theorem mon_unStk {iP cP wP sP oP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {F : Mem 64 → Prop} (sW : List (BitVec 64)) (c' m0' m1' : BitVec 64) (m' : Mem 64)
    (hL : sW.length = 32)
    (hm' : (array (t := i64) sP sW ⋆ (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ F) ⋆
      array (t := i64) oP [c', m0', m1']) m') :
    (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region sP 256 ⋆
      array (t := i64) oP [c', m0', m1'] ⋆ F) m' := by
  rw [← bvp_arr64_eq] at hm'; sep_frame hm'
  exact fun _ h => array64_to_region_len hL (by decide) h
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
    · subst hi0; rw [cpc_getD_set_eq (hstkL.symm ▸ hsp), bv32_setWidth64_toNat]
      exact ⟨Nat.lt_trans h0N htLt, h0S⟩
    · rw [cpc_getD_set_ne hi0]; exact hsOk i (bvp_lt_of_lt_succ_ne hi hi0)
  · have hev := ((hHom.2 t32.toNat htLt nr hnr htS).1 har1 hopNeg)
    have h0 := hiS val hHom; dsimp only at h0; rw [hev] at h0
    rw [pTids_succ, evProd_snoc]; dsimp [stk']
    rw [pTids_congr _ sp1 sp1 _ (Nat.le_refl _), cpc_getD_set_eq (hstkL.symm ▸ hsp),
      bv32_setWidth64_toNat]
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
  have hmReg : (region sP 256 ⋆ Rmon0) m := by fperm [Rmon0, Rmon] hm
  obtain ⟨stk0, hstk0L, hmCarv⟩ := region_carve_array64_frame (cnt := 32) (rem := 256) (d_true rfl)
    (d_true rfl) hmReg
  rw [bvp_arr64_eq, show 256 - 8 * 32 = 0 from rfl, region_zero] at hmCarv
  have hmSt0 : (bytes wP st.toBytes ⋆ (array (t := i64) sP stk0 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
    array (t := i64) oP [o0, o1, o2] ⋆ F)) m := by fperm [Rmon0, Rmon] hmCarv
  fsplit_wp monPrologueSlice_eq
  refine wp_let_tail fun kLoop hkLoop => ?_
  unfold monPrologueSlice; fsteps_straight; refine wp_load_state_0 hmSt0 rfl ?_
  fsteps_straight; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (d_true rfl) st.slice_cert_ptr ?_
  fsteps_straight; rw [hstCert]
  have hmStk0 : (array (t := i64) sP stk0 ⋆ (bytes wP st.toBytes ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
    array (t := i64) oP [o0, o1, o2] ⋆ F)) m := by fperm [Rmon0, Rmon] hmCarv
  fsteps_straight; refine bvp_wp_st64 sP 0 (hstk0L.symm ▸ d_true rfl) hmStk0 (by dsimp [Arg.val])
    fun m0 hm0 => ?_
  have hmSt_m0 : (bytes wP st.toBytes ⋆ (array (t := i64) sP (stk0.set 0 (BitVec.setWidth 64 rT)) ⋆
    bytes iP in0 ⋆ bytes cP cert ⋆ array (t := i64) oP [o0, o1, o2] ⋆ F)) m0 := by fperm hm0
  fsteps_straight
  refine wp_load_state_u32 108 hmSt_m0 (congrArg (_ + ·) rfl) (d_true rfl) st.slice_total_nodes ?_
  rw [hsTN]; fsteps_straight; rw [← hkLoop]
  refine wp_loop_inv (ts := [i64, i64, i64, i64, i64]) (fun p ml =>
      p.2.2.2.1.toNat ≤ 32 ∧ monomValid p.2.1 p.2.2.1 ∧ ∃ sW : List (BitVec 64), sW.length = 32 ∧
        (array (t := i64) sP sW ⋆ Rmon0) ml ∧
        (∀ i < p.2.2.2.1.toNat, (sW.getD i 0#64).toNat < d.nNodes ∧
          d.nodeSortExt (sW.getD i 0#64).toNat = .bv w) ∧
        ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
          evalTerm env ⟨p.1, p.2.1, p.2.2.1⟩ * evProd val (pTids sW p.2.2.2.1.toNat) = val rT.toNat)
    (fun p _ => p.2.2.2.2.1.toNat)
    (fun J hJ => by
      fsteps_straight
      refine hJ (1#64, 0#64, 0#64, 1#64, _, ()) m0 ⟨by dsimp only; decide,
        ⟨by dsimp only; decide, by dsimp only; decide⟩,
        stk0.set 0 (BitVec.setWidth 64 rT), by simp [hstk0L], by fperm [Rmon0, Rmon] hm0,
        fun i hi => ?_, fun val _ => ?_⟩
      · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        rw [cpc_getD_set_eq (hstk0L.symm ▸ d_true rfl), bv32_setWidth64_toNat]; exact ⟨hrLt, hrS⟩
      · dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, pTids, List.range_one,
          List.map_singleton, cpc_getD_set_eq (hstk0L.symm ▸ d_true rfl), bv32_setWidth64_toNat]
        unfold evalTerm evProd
        rw [truncate_one (validWidth_pos hw), evalMonom_zero, BitVec.mul_one, List.foldl_cons,
          List.foldl_nil, BitVec.one_mul, BitVec.one_mul])
    (fun J p ml hInv ih => ?_)
  rcases p with ⟨cBv, m0Bv, m1Bv, spB, bB, ⟨⟩⟩
  rcases hInv with ⟨hspLe, hval, sW, hstkL, hmL, hsOk, hinv⟩
  have hr0L : Q (0#64, ()) ml := hQ 0#64 o0 o1 o2 ml (Or.inl rfl) (mon_unStk sW o0 o1 o2 ml hstkL
    (by fperm [Rmon0, Rmon] hmL)) (fun h => absurd h (d_true rfl))
  fsteps_straight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
    (fun _ _ m' hm' => by
      subst m'; try dsimp only [Blocks.get]; fguard_ok hr0L => hsp0B
      have hsp0 : spB.toNat = 0 := by rw [hsp0B]; rfl
      have hmOut : (array (t := i64) oP [o0, o1, o2] ⋆ (array (t := i64) sP sW ⋆ Rmon)) ml :=
        by fperm [Rmon0] hmL
      fsteps_straight; refine bvp_wp_st64 oP 0 (by simp) hmOut (by dsimp [Arg.val]) fun m1 hm1 => ?_
      fsteps_straight; refine bvp_wp_st64 oP 1 (by simp) hm1 (by dsimp [Arg.val]) fun m2 hm2 => ?_
      fsteps_straight; refine bvp_wp_st64 oP 2 (by simp) hm2 (by dsimp [Arg.val]) fun m3 hm3 => ?_
      fsteps_straight; refine hQ 1#64 cBv m0Bv m1Bv m3 (Or.inr rfl)
        (mon_unStk sW cBv m0Bv m1Bv m3 hstkL (by fperm [Rmon] hm3))
        fun _ => ⟨hval, fun val hHom => ?_⟩
      have h1 := hinv val hHom; rw [hsp0] at h1; simpa [pTids, evProd] using h1)
    (fun Jexit hJexit => ?_)
  frecipe bvp_gt (hJexit () ml rfl) hspPosB
  frecipe bvp_gt (hJexit () ml rfl) hbudPosB
  let sp1 := spB - 1#64; obtain ⟨hspPos, hbudPos, hsp1Nat, hbud1⟩ := pop_sp
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hspPosB; exact hspPosB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbudPosB; exact hbudPosB)
  change sp1.toNat = spB.toNat - 1 at hsp1Nat
  have hsp1LtSp : sp1.toNat < spB.toNat := hsp1Nat.symm ▸ bvp_sub1_lt hspPos
  have hsp1Lt32 : sp1.toNat < 32 := Nat.lt_of_lt_of_le hsp1LtSp hspLe
  have hsp1Mul8 : sp1 * 8#64 = BitVec.ofNat 64 (8 * sp1.toNat) := by
    have h8 : 8 * sp1.toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsp1Lt32 (d_true rfl)) (d_true rfl)
    apply BitVec.eq_of_toNat_eq; rw [bv64_mul8_toNat_of_lt h8, bv64_ofNat_toNat_of_lt h8]
  have hmStkL : (array (t := i64) sP sW ⋆ Rmon0) ml := hmL
  fsteps_straight; refine wp_ld64 sP sp1.toNat (hstkL.symm ▸ hsp1Lt32) hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1Mul8) ?_
  have hgetEq : sW[sp1.toNat]'(hstkL.symm ▸ hsp1Lt32) = sW.getD sp1.toNat 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hstkL.symm ▸ hsp1Lt32),
      Option.getD_some]
  rw [hgetEq]; let t64 := sW.getD sp1.toNat 0#64; let t32 := BitVec.setWidth 32 t64
  rcases hsOk sp1.toNat hsp1LtSp with ⟨htid64Lt, htid64Sort⟩
  have htid32Nat : t32.toNat = t64.toNat := by
    dsimp [t32]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans htid64Lt htotN32)]
  have htLt : t32.toNat < d.nNodes := by rwa [htid32Nat]
  have htS : d.nodeSortExt t32.toNat = .bv w := by rwa [htid32Nat]
  have hspBEq : spB.toNat = sp1.toNat + 1 := (Nat.sub_add_cancel hspPos).symm ▸ hsp1Nat ▸ rfl
  have hiS : ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
      evalTerm env ⟨cBv, m0Bv, m1Bv⟩ * (evProd val (pTids sW sp1.toNat) * val t32.toNat) =
        val rT.toNat := fun val hHom => by
    have h := hinv val hHom
    rwa [hspBEq, pTids_succ, evProd_snoc, ← htid32Nat] at h
  have hmCL : (bytes cP cert ⋆ (array (t := i64) sP sW ⋆ bytes iP in0 ⋆ bytes wP st.toBytes ⋆ array
    (t := i64) oP [o0, o1, o2] ⋆ F)) ml := by fperm [Rmon0, Rmon] hmL
  fsteps_straight
  refine wp_loop_inv (ts := [i64, i64, i32, i64]) (fun p mlV =>
      mlV = ml ∧ p.2.2.2.1.toNat ≤ nvB.toNat ∧ monomValid p.1 p.2.1 ∧
      ((p.2.2.1 = 0#32 ∧ p.1 = m0Bv ∧ p.2.1 = m1Bv) ∨
        (p.2.2.1 = 1#32 ∧ p.2.2.2.1.toNat = nvB.toNat ∧
        ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
          evalTerm env ⟨cBv, p.1, p.2.1⟩ * evProd val (pTids sW sp1.toNat) = val rT.toNat)))
    (fun p _ => nvB.toNat - p.2.2.2.1.toNat)
    (fun Jv hJv => by
      fsteps_straight
      exact hJv (m0Bv, m1Bv, 0#32, 0#64, ()) ml ⟨rfl, Nat.zero_le _, hval, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    (fun Jv p mlV hInvV ihV => ?_)
  rcases p with ⟨m0C, m1C, matC, vC, ⟨⟩⟩
  rcases hInvV with ⟨hmlV, hvLe, hvalC, hmatSt⟩
  subst mlV; fsteps_straight; refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => ?_)
  · have hvLt : vC.toNat < nvB.toNat := by dsimp [Arg.val] at hvLtB; simpa [BitVec.ult] using hvLtB
    have hv16 : vC.toNat < 16 := Nat.lt_of_lt_of_le hvLt hnv16
    have hvo := bvp_vm_off4 (vC := vC) hv16
    have hvoBnd : vmO + 4 * (1 + vC.toNat) + 4 ≤ cert.length := by
      have h1 : 4 * (1 + vC.toNat) + 4 = 4 * (1 + (vC.toNat + 1)) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.add_assoc]
      rw [Nat.add_assoc, h1]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
        (Nat.add_le_add_left (Nat.succ_le_of_lt hvLt) 1)) vmO) hvmB
    c0_hstep_nobound; fsteps_straight; c0_hcall hAux32
    refine ⟨cP, cert, vmO, _, hvmP, hcF, hvo.symm ▸ hvoBnd, hmCL, ?_⟩; dsimp only; fsteps_straight
    refine wp_jnz_split' (fun hmatchB => ?_) (fun _ => by
      c0_hfast_nobound
      have hv1 : (vC + 1#64).toNat = vC.toNat + 1 :=
        bvp_bv64_succ hv16 (d_true rfl)
      rcases hmatSt with ⟨h0, hm0E, hm1E⟩ | ⟨_, hvEq, _⟩
      · exact ihV (m0C, m1C, matC, vC + 1#64, ()) ml
          (by dsimp only; rw [hv1]; exact bvp_sub_succ_lt hvLt)
          ⟨rfl, hv1.symm ▸ Nat.succ_le_of_lt hvLt, hvalC, Or.inl ⟨h0, hm0E, hm1E⟩⟩
      · exact absurd (hvEq ▸ hvLt) (Nat.lt_irrefl _))
    have hmatchNat : (auxRd32 (cert.drop vmO) (4 * (1 + vC.toNat))).toNat = t32.toNat := by
      have hn := congrArg BitVec.toNat
        (beq_iff_eq.mp (by dsimp [Arg.val] at hmatchB; exact hmatchB))
      change (auxRd32 cert (vmO + (((1 : Val i64) + vC) <<< (OfNat.ofNat 2 : Nat)).toNat)).toNat =
        _ at hn
      rwa [hvo, ← auxRd32_drop, bv32_setWidth64_toNat] at hn
    fsteps_straight
    refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) (fun p m' => m' = ml ∧
      p.1 = (if vC.toNat < 8 then m0C + (1#64 <<< (8 * vC.toNat)) else m0C) ∧ p.2 = (if vC.toNat < 8
      then m1C else m1C + (1#64 <<< (8 * (vC.toNat - 8)))))
      (fun _ p m' hp => by
        rcases p with ⟨m0N, m1N⟩; rcases hp with ⟨hm', hm0N, hm1N⟩
        subst m'; try dsimp only [Blocks.get]; fguard_ok hr0L => hmaskB
        have hvalN : monomValid m0N m1N := monomValid_of_or_and_eq_zero hmaskB
        c0_hfast_nobound; rcases hmatSt with ⟨_, hm0E, hm1E⟩ | ⟨_, hvEq, _⟩
        · refine ihV (m0N, m1N, 1#32, nvB, ()) ml
            (by dsimp only; rw [Nat.sub_self]; exact Nat.sub_pos_of_lt hvLt)
            ⟨rfl, Nat.le_refl _, hvalN, Or.inr ⟨rfl, rfl, fun val hHom => ?_⟩⟩
          have hvEnv : val ((vmT.getD vC.toNat 0).toNat) = val t32.toNat := by
            rw [vmT_getD hvLt, hmatchNat]
          rw [← hiS val hHom]; unfold evalTerm
          dsimp only at hm0N hm1N hm0E hm1E ⊢; rw [hm0N, hm1N, hm0E, hm1E]
          by_cases h8 : vC.toNat < 8
          · simp only [h8, ↓reduceIte]; rw [evMon_lo h8 hval _, hvEnv]
            rw [BitVec.mul_assoc, BitVec.mul_assoc, BitVec.mul_assoc,
              BitVec.mul_comm (val t32.toNat)]
          · simp only [h8, ↓reduceIte]; rw [evMon_hi (Nat.le_of_not_lt h8) hv16 hval _, hvEnv]
            rw [BitVec.mul_assoc, BitVec.mul_assoc, BitVec.mul_assoc,
              BitVec.mul_comm (val t32.toNat)]
        · exact absurd (hvEq ▸ hvLt) (Nat.lt_irrefl _))
      (fun Jlane hJlane => ?_)
    refine wp_jnz_split' (fun hv8B => ?_) (fun hvGe8B => ?_)
    · fsteps_straight
      have hv8 : vC.toNat < 8 := by
        dsimp [Arg.val] at hv8B; simpa [liftCmp, CmpOp.evalBool, CmpOp.evalBits, BitVec.ult] using
          hv8B
      rw [vshl_lo hv8]; exact hJlane (_, _) ml ⟨rfl, by simp [hv8], by simp [hv8]⟩
    · fsteps_straight
      have hnot8 : ¬ vC.toNat < 8 := by
        dsimp [Arg.val] at hvGe8B
        simpa [liftCmp, CmpOp.evalBool, CmpOp.evalBits, BitVec.ult] using hvGe8B
      have hvGe8 : 8 ≤ vC.toNat := Nat.le_of_not_lt hnot8
      rw [vshl_hi hvGe8 hv16]; exact hJlane (_, _) ml ⟨rfl, by simp [hnot8], by simp [hnot8]⟩
  · c0_hstep_nobound; fsteps_straight
    refine wp_jnz_split' (fun hmat0B => ?_) (fun hmatNeB => by
      c0_hfast_nobound
      have hmatNe : matC ≠ 0#32 := beq_eq_false_iff_ne.mp
        (by dsimp [Arg.val] at hmatNeB; exact hmatNeB)
      rcases hmatSt with ⟨h0, _, _⟩ | ⟨_, _, hdone⟩
      · exact absurd h0 hmatNe
      · exact ih (cBv, m0C, m1C, sp1, bB - 1#64, ()) ml hbud1
          ⟨Nat.le_of_lt hsp1Lt32, hvalC, sW, hstkL, hmL,
            fun i hi => hsOk i (Nat.lt_trans hi hsp1LtSp), hdone⟩)
    have hmat0 : matC = 0#32 := beq_iff_eq.mp (by dsimp [Arg.val] at hmat0B; exact hmat0B)
    rcases hmatSt with ⟨_, hm0E, hm1E⟩ | ⟨h1, _, _⟩
    · dsimp only at hm0E hm1E; cases hm0E; cases hm1E
      obtain ⟨nr, hnr⟩ := bvp_nodeRec?_of_lt htLt
      have hnb := nodeRec_bounds_of_rawDagCtx hctx htLt hnr; dsimp only at hnb
      rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, hLitB, _, _⟩
      have hchSorts := bvp_ch_sorts hctx htLt hnr
      have hmBL : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sP sW ⋆ bytes wP st.toBytes ⋆
        array (t := i64) oP [o0, o1, o2] ⋆ F)) ml := by
        unfold cpcBufs; simp only [↓reduceIte]; fperm [Rmon0, Rmon] hmL
      have hmDagL : (bytes iP in0 ⋆ bytes cP cert ⋆ _) ml := hmBL; fsteps_straight; c0_hcall hAddr
      refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact htLt, hmBL, ?_⟩
      obtain ⟨Rnode, hmN⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) hmBL
      let raw := rawNodeRec in0 cert t32.toNat
      change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ Rnode) ml at hmN
      dsimp only; fsteps_straight; refine bvp_ld_opar hmN (congrArg (_ + ·) rfl) ?_
      fsteps_straight; refine bvp_ld_opar hmN (congrArg (_ + ·) rfl) ?_
      fsteps_straight; c0_hstep_nobound
      refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_) (fun
        JnotLit hJnotLit => ?_)
      · subst m'; try dsimp only [Blocks.get]; c0_hstep_nobound; fsteps_straight
        refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_) (fun
          JnotNeg hJnotNeg => ?_)
        · subst m'; try dsimp only [Blocks.get]
          frecipe bvp_gt hr0L har2B; frecipe bvp_gt hr0L hopMulB
          obtain ⟨har2, hopMul⟩ := bvp_dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq hopEq
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopMulB; exact hopMulB)
          rcases hchSorts.2 w htS har2 (Or.inr (Or.inr hopMul)) with ⟨h0N, h1N, h0S, h1S⟩
          fguard_ok hr0L => hsp2B; change (sp1 + 2#64).toNat ≤ 32 at hsp2B
          have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 :=
            bv64_add_toNat (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hsp1Lt32 2) (d_true rfl))
          have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ hsp2B
          fsteps_straight; refine bvp_ld_a0 hmN rfl ?_
          rw [ha0Eq]; fsteps_straight
          refine bvp_wp_st64 sP sp1.toNat (hstkL.symm ▸ hsp1Lt32) hmStkL
            (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1Mul8) fun m1 hm1 => ?_
          have hmBufs1 : (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sP (sW.set sp1.toNat
            (BitVec.setWidth 64 nr.a0.toBitVec)) ⋆ bytes wP st.toBytes ⋆ array (t := i64) oP [o0,
            o1, o2] ⋆ F)) m1 := by
            unfold cpcBufs; simp only [↓reduceIte]; dsimp only [Arg.val] at hm1
            fperm [Rmon0, Rmon] hm1
          have hmNode1 := (focus_rawNodeRec hdag (by rw [hnbE]; exact htLt) hmBufs1).choose_spec
          change (bytes (rawNodeAddr iP cP in0 cert t32.toNat) raw.toBytes ⋆ _) m1 at hmNode1
          fsteps_straight; refine bvp_ld_a1 hmNode1 rfl ?_
          rw [ha1Eq]
          have hsp1_1Lt32 : sp1.toNat + 1 < 32 :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) _) hsp2Le
          have hsp1_1Mul8 : (sp1 + 1#64) * 8#64 = BitVec.ofNat 64 (8 * (sp1.toNat + 1)) := by
            have ha : (sp1 + 1#64).toNat = sp1.toNat + 1 :=
              bvp_bv64_succ hsp1Lt32 (d_true rfl)
            have h8 : 8 * (sp1.toNat + 1) < 2 ^ 64 :=
              Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsp1_1Lt32 (d_true rfl)) (d_true rfl)
            apply BitVec.eq_of_toNat_eq; rw [bv64_mul8_toNat_of_lt (ha.symm ▸ h8), ha,
              bv64_ofNat_toNat_of_lt h8]
          fsteps_straight
          refine bvp_wp_st64 sP (sp1.toNat + 1)
            ((List.length_set ..).symm ▸ hstkL.symm ▸ hsp1_1Lt32)
            hm1 (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1_1Mul8) fun m2 hm2 => ?_
          c0_hfast_nobound
          let stk' := (sW.set sp1.toNat (BitVec.setWidth 64 nr.a0.toBitVec)).set (sp1.toNat + 1)
            (BitVec.setWidth 64 nr.a1.toBitVec)
          obtain ⟨hokN, hevStk⟩ := mon_push2 (d := d) hsp2Le hstkL (Nat.lt_trans h0N htLt)
            (Nat.lt_trans h1N htLt) h0S h1S (fun i hi => hsOk i (Nat.lt_trans hi hsp1LtSp))
          refine ih (cBv, m0Bv, m1Bv, sp1 + 2#64, bB - 1#64, ()) m2 hbud1 ⟨hsp2Nat ▸ hsp2Le,
            hvalC, stk', by simp [stk', hstkL], by fperm [Rmon0, Rmon] hm2,
            hsp2Nat ▸ hokN, fun val hHom => ?_⟩
          have hev := ((hHom.2 t32.toNat htLt nr hnr htS).2.2.2.1 har2 hopMul)
          have h0 := hiS val hHom; rw [hev] at h0; rw [hsp2Nat]; dsimp only [stk'] at hevStk ⊢
          rw [hevStk val, ← h0]
        · frecipe bvp_gt (hJnotNeg () ml rfl) har1B
          frecipe bvp_gt (hJnotNeg () ml rfl) hopNegB
          obtain ⟨har1, hopNeg⟩ := bvp_dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq hopEq
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B; exact har1B)
            (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB; exact hopNegB)
          rcases hchSorts.1 w htS har1 hopNeg with ⟨h0N, h0S⟩
          fguard_ok hr0L => hspLt32; change sp1.toNat < 32 at hspLt32
          fsteps_straight; refine bvp_ld_a0 hmN rfl ?_
          rw [ha0Eq]; fsteps_straight
          refine bvp_wp_st64 sP sp1.toNat (hstkL.symm ▸ hsp1Lt32) hmStkL
            (by dsimp only [Arg.val]; exact congrArg (sP + ·) hsp1Mul8) fun m1 hm1 => ?_
          c0_hfast_nobound; have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 :=
            bvp_bv64_succ hsp1Lt32 (d_true rfl)
          let stk' := sW.set sp1.toNat (BitVec.setWidth 64 nr.a0.toBitVec)
          obtain ⟨hokN, hevOk⟩ := mon_neg_ok hw hstkL hsp1Lt32 htLt hnr htS har1 hopNeg h0N h0S
            (fun i hi => hsOk i (Nat.lt_trans hi hsp1LtSp)) hiS
          refine ih (cBv * 0xFFFFFFFFFFFFFFFF#64, m0Bv, m1Bv, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
            ⟨hsp1_1.symm ▸ Nat.succ_le_of_lt hsp1Lt32, hvalC, stk', by simp [stk', hstkL],
              by fperm [Rmon0, Rmon] hm1, by rw [hsp1_1]; exact hokN, by rw [hsp1_1]; exact hevOk⟩
      · frecipe bvp_gt (hJnotLit () ml rfl) har4B
        frecipe bvp_gt (hJnotLit () ml rfl) hopLitB
        obtain ⟨har4, hopLit⟩ := bvp_dec_ar_op .literal NodeOp.bvLit.toUInt16 harEq hopEq
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har4B; exact har4B)
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopLitB; exact hopLitB)
        have hlB : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode t32.toNat).size := hLitB har4
        fsteps_straight; c0_hcall hLitBnd; refine ⟨in0, cert, _, hdag, hmDagL, ?_⟩; dsimp only
        c0_hstep_nobound; fsteps_straight; refine bvp_ld_a1 hmN rfl ?_
        rw [ha1Eq]; fsteps_straight; refine wp_jnz_split'
          (fun ha1_0B => by
            c0_hfast_nobound; have ha1_0 : nr.a1.toNat = 0 := by
              have h := beq_iff_eq.mp (by dsimp [Arg.val] at ha1_0B; exact ha1_0B)
              change nr.a1.toBitVec.toNat = 0; rw [h]; rfl
            refine ih (0#64, m0Bv, m1Bv, sp1, bB - 1#64, ()) ml hbud1
              ⟨Nat.le_of_lt hsp1Lt32, hvalC, sW, hstkL, hmL,
                fun i hi => hsOk i (Nat.lt_trans hi hsp1LtSp), fun val hHom => ?_⟩
            have hl0 := (bvLit_ev hHom hw htLt hnr htS har4 hopLit hlB).1 ha1_0
            have h0 := hiS val hHom; dsimp only at h0
            rw [hl0, BitVec.mul_zero, BitVec.mul_zero] at h0
            dsimp only; unfold evalTerm; simp [← h0])
          (fun ha1_ne0B => by
            have ha1Pos : 0 < nr.a1.toNat := Nat.pos_of_ne_zero fun hz =>
              beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at ha1_ne0B; exact ha1_ne0B)
                (BitVec.eq_of_toNat_eq (show nr.a1.toBitVec.toNat = (0#32).toNat from hz))
            fsteps_straight; refine bvp_ld_a0 hmN rfl ?_
            rw [ha0Eq]; fsteps_straight; refine wp_jnz_split' (fun _ => ?_)
              (fun _ => by c0_hfast_nobound; exact hr0L)
            have ha0LtLits : nr.a0.toNat < (d.litsForNode t32.toNat).size :=
              lt_of_add_le hlB ha1Pos
            fsteps_straight; refine wp_lit64 hLitBase hRd64 hctx ha0LtLits hmDagL hmN ha0Eq ?_
            c0_hfast_nobound
            let w0Bv := ((d.litsForNode t32.toNat)[nr.a0.toNat]'ha0LtLits).toBitVec
            refine ih (cBv * w0Bv, m0Bv, m1Bv, sp1, bB - 1#64, ()) ml hbud1
              ⟨Nat.le_of_lt hsp1Lt32, hvalC, sW, hstkL, hmL,
                fun i hi => hsOk i (Nat.lt_trans hi hsp1LtSp), fun val hHom => ?_⟩
            have hlv := (bvLit_ev hHom hw htLt hnr htS har4 hopLit hlB).2 ha1Pos ha0LtLits
            have h0 := hiS val hHom; rw [hlv] at h0; unfold evalTerm at h0 ⊢; dsimp only at h0 ⊢
            rw [truncate_mul (validWidth_le64 hw), ← h0, BitVec.mul_assoc, BitVec.mul_assoc,
              BitVec.mul_assoc, BitVec.mul_comm (w0Bv.truncate w), BitVec.mul_assoc])
    · rw [hmat0] at h1; cases h1
private theorem nNodes_lt_noneId {iP cP : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c : Cert}
    (hdag : RawDagFramed true iP in0 cP cert) (hnbE : rawNodeBound true in0 cert =
    (⟨p, c⟩ : DagView).nNodes) : (⟨p, c⟩ : DagView).nNodes < noneId.toNat := by
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨_, _, _, _, hbnd⟩; rw [← hnbE]; unfold rawNodeBound; exact hbnd
private noncomputable def packTids (t1 t2 : BitVec 32) : BitVec 64 :=
  BitVec.setWidth 64 t1 ||| (BitVec.setWidth 64 t2 <<< (32 : Nat))
private theorem getLsbD_ge32 (x : BitVec 32) {i : Nat} (hi : 32 ≤ i) : x.getLsbD i = false := by
  have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (d_true rfl : 0 < 2) hi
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
    rw [getLsbD_ge32 t1 (Nat.le_add_right 32 i), Bool.and_false]
  rw [h1, Bool.false_or]
  rcases Nat.lt_or_ge i 32 with h32 | h32
  · have h64 : 32 + i < 64 := Nat.add_lt_add_left h32 32
    have h32' : ¬ (32 + i < 32) := Nat.not_lt_of_ge (Nat.le_add_right 32 i)
    simp [h32, h64, h32', hi, Nat.add_sub_cancel_left]
  · have h64 : ¬ (32 + i < 64) := Nat.not_lt_of_ge (Nat.add_le_add_left h32 32)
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
private noncomputable def accFac {w : Nat} (val : Nat → BitVec w) (t2 : Nat) : BitVec w :=
  if t2 = noneId.toNat then 1#w else val t2
private theorem accFac_none {w : Nat} (val : Nat → BitVec w) : accFac val noneId.toNat = 1#w := by
  simp [accFac]
private theorem accFac_ne {w : Nat} (val : Nat → BitVec w) {t2 : Nat} (hne : t2 ≠ noneId.toNat) :
    accFac val t2 = val t2 := by simp [accFac, hne]
private noncomputable def evAccSum {w : Nat} (val : Nat → BitVec w)
    (stk : List (Nat × Nat × BitVec 64)) :
    BitVec w :=
  stk.foldl (fun s e => s + e.2.2.truncate w * val e.1 * accFac val e.2.1) 0#w
private theorem evAccSum_snoc {w : Nat} (val : Nat → BitVec w) (stk : List (Nat × Nat × BitVec 64))
    (t1 t2 : Nat) (sc : BitVec 64) :
    evAccSum val (stk ++ [(t1, t2, sc)]) =
      evAccSum val stk + sc.truncate w * val t1 * accFac val t2 := by
  simp [evAccSum, List.foldl_append]
private noncomputable def sTriples (sW : List (BitVec 64)) (sp : Nat) :
    List (Nat × Nat × BitVec 64) :=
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
  rcases bvp_mul2_lt hi with ⟨h0, h1⟩
  rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le h0 hk)),
    cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 hk))]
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
  rw [← bvp_arr64_eq] at hm
  rw [← region_merge_of_sum rfl (show 512 + 256 = 768 from rfl) (by decide)]
  sep_frame hm; exact fun _ h => array64_to_region_len hlen (by decide) h
private theorem acc_uncarve2 {sp0 : BitVec 64} {u0 u1 u2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array (t := i64) (sp0 + 800#64) [u0, u1, u2] ⋆
      region (sp0 + 824#64) 200 ⋆ R) m) : (region (sp0 + 800#64) 224 ⋆ R) m := by
  have hsum : (sp0 + 800#64) + 24#64 = sp0 + 824#64 := by rw [BitVec.add_assoc]; rfl
  rw [← bvp_arr64_eq] at hm
  rw [← region_merge_of_sum rfl (show 24 + 200 = 224 from rfl) (by decide), hsum]
  sep_frame hm; exact fun _ h => array64_to_region_len (n := 3) rfl (by decide) h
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
  have h2sp : 2 * sp1.toNat < 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsp (d_true rfl)) (d_true rfl)
  have hsp1 : sp1.toNat + 1 < 33 := Nat.add_lt_add_right hsp 1
  have h2sp2 : 2 * sp1.toNat + 2 < 66 := Nat.add_lt_add_right h2sp 2
  have h2sp3 : 2 * sp1.toNat + 3 < 67 := Nat.add_lt_add_right h2sp 3
  have hs0 : (sp1 <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * sp1.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change sp1.toNat * 2 % 2 ^ 64 = _
    rw [Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_trans h2sp (d_true rfl))]
  have ha1 : (sp1 + (1 : Val i64)).toNat = sp1.toNat + 1 :=
    bvp_bv64_succ hsp (d_true rfl)
  have hs1 : ((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * sp1.toNat + 2 := by
    rw [BitVec.toNat_shiftLeft, ha1, Nat.shiftLeft_eq]
    change (sp1.toNat + 1) * 2 % 2 ^ 64 = _
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mod_eq_of_lt (Nat.lt_trans h2sp2 (d_true rfl))]
  have hb0 : ((sp1 <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)).toNat = 2 * sp1.toNat + 1 :=
    (bvp_bv64_succ (hs0.symm ▸ h2sp) (d_true rfl)).trans (congrArg (· + 1) hs0)
  have hb1 : (((sp1 + (1 : Val i64)) <<< (OfNat.ofNat 1 : Nat)) + (1 : Val i64)).toNat = 2 *
    sp1.toNat + 3 :=
    (bvp_bv64_succ (hs1.symm ▸ h2sp2) (d_true rfl)).trans (congrArg (· + 1) hs1)
  have hmul8 : ∀ (x : BitVec 64) (n : Nat), x.toNat = n → n < 67 →
      x * (8 : Val i64) = BitVec.ofNat 64 (8 * n) := fun x n hx hn => by
    have h8 : 8 * n < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (d_true rfl)) (d_true rfl)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hx, show (8 : Val i64).toNat = 8 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt h8, bv64_ofNat_toNat_of_lt h8]
  exact ⟨hmul8 _ _ hs0 (Nat.lt_trans h2sp (d_true rfl)),
    hmul8 _ _ hb0 (Nat.lt_trans (Nat.add_lt_add_right h2sp 1) (d_true rfl)),
    hmul8 _ _ hs1 (Nat.lt_trans h2sp2 (d_true rfl)), hmul8 _ _ hb1 h2sp3⟩
private theorem acc_push1 {d : DagView} {w sp : Nat} {t1 t2 : BitVec 32} {sc1 : BitVec 64}
    {sW : List (BitVec 64)} (hsp : sp < 32) (hstkL : sW.length = 64)
    (ht1 : t1.toNat < d.nNodes ∧ d.nodeSortExt t1.toNat = .bv w)
    (ht2 : t2.toNat = noneId.toNat ∨ (t2.toNat < d.nNodes ∧ d.nodeSortExt t2.toNat = .bv w))
    (hsOk : ∀ i < sp, AccEntryOk d w (sW.getD (2 * i) 0#64)) :
    let stk' := (sW.set (2 * sp) (packTids t1 t2)).set (2 * sp + 1) sc1
    (∀ i < sp + 1, AccEntryOk d w (stk'.getD (2 * i) 0#64)) ∧
    ∀ val : Nat → BitVec w, evAccSum val (sTriples stk' (sp + 1)) = evAccSum val (sTriples sW sp) +
      sc1.truncate w * val t1.toNat * accFac val t2.toNat := by
  rcases bvp_mul2_lt hsp with ⟨h0L, h1L⟩
  have h0S : 2 * sp < sW.length := hstkL.symm ▸ h0L
  have h1S : 2 * sp + 1 < sW.length := hstkL.symm ▸ h1L
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi0 : i = sp
    · subst hi0; rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), cpc_getD_set_eq h0S]
      exact accEntryOk_pack ht1 ht2
    · have hiLt : i < sp := bvp_lt_of_lt_succ_ne hi hi0
      rcases bvp_mul2_lt hiLt with ⟨hi2, _⟩
      rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_trans hi2 (Nat.lt_succ_self _))),
        cpc_getD_set_ne (Nat.ne_of_lt hi2)]; exact hsOk i hiLt
  · rw [sTriples_succ, evAccSum_snoc]; dsimp [stk']
    rw [sTriples_congr _ sp (2 * sp + 1) _ (Nat.le_succ _),
      sTriples_congr _ sp (2 * sp) _ (Nat.le_refl _),
      cpc_getD_set_eq ((List.length_set ..).symm ▸ h1S),
      cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), cpc_getD_set_eq h0S]
    rw [show (4294967295 : Nat) = (0xFFFFFFFF#64).toNat from rfl, ← BitVec.toNat_and,
      packTids_lo32, packTids_hi32, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans t1.isLt (d_true rfl)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans t2.isLt (d_true rfl))]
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
  have hsp1Lt : sp + 1 < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) sp) hsp2
  have hspLt : sp < 32 := Nat.lt_trans (Nat.lt_succ_self sp) hsp1Lt
  rcases bvp_mul2_lt hspLt with ⟨h0L, h1L⟩
  rcases bvp_mul2_lt hsp1Lt with ⟨h2L, h3L⟩
  have h2eq : 2 * (sp + 1) = 2 * sp + 2 := Nat.mul_succ 2 sp
  have h3eq : 2 * (sp + 1) + 1 = 2 * sp + 3 := congrArg (· + 1) h2eq
  have h0S : 2 * sp < sW.length := hstkL.symm ▸ h0L
  have h1S : 2 * sp + 1 < sW.length := hstkL.symm ▸ h1L
  have h2S : 2 * sp + 2 < sW.length := hstkL.symm ▸ h2eq ▸ h2L
  have h3S : 2 * sp + 3 < sW.length := hstkL.symm ▸ h3eq ▸ h3L
  have hne01 : 2 * sp ≠ 2 * sp + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hne02 : 2 * sp ≠ 2 * sp + 2 := Nat.ne_of_lt (Nat.lt_add_of_pos_right (d_true rfl))
  have hne03 : 2 * sp ≠ 2 * sp + 3 := Nat.ne_of_lt (Nat.lt_add_of_pos_right (d_true rfl))
  have hne12 : 2 * sp + 1 ≠ 2 * sp + 2 := Nat.ne_of_lt (Nat.add_lt_add_left (d_true rfl : 1 < 2) _)
  have hne13 : 2 * sp + 1 ≠ 2 * sp + 3 := Nat.ne_of_lt (Nat.add_lt_add_left (d_true rfl : 1 < 3) _)
  have hne23 : 2 * sp + 2 ≠ 2 * sp + 3 := Nat.ne_of_lt (Nat.add_lt_add_left (d_true rfl : 2 < 3) _)
  intro stk'; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · dsimp [stk']; by_cases hi1 : i = sp + 1
    · subst hi1; rw [h2eq, cpc_getD_set_ne hne23,
        cpc_getD_set_eq (((List.length_set ..).trans (List.length_set ..)).symm ▸ h2S)]
      exact accEntryOk_pack hl1 hr1
    · have hiLt1 : i < sp + 1 := bvp_lt_of_lt_succ_ne hi hi1
      rcases bvp_mul2_lt hiLt1 with ⟨hi2, _⟩
      rw [h2eq] at hi2
      rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_trans hi2 (Nat.lt_succ_self _))),
        cpc_getD_set_ne (Nat.ne_of_lt hi2)]
      by_cases hi0 : i = sp
      · subst hi0; rw [cpc_getD_set_ne hne01, cpc_getD_set_eq h0S]; exact accEntryOk_pack hl0 hr0
      · have hiLt0 : i < sp := bvp_lt_of_lt_succ_ne hiLt1 hi0
        rcases bvp_mul2_lt hiLt0 with ⟨hi02, _⟩
        rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_trans hi02 (Nat.lt_succ_self _))),
          cpc_getD_set_ne (Nat.ne_of_lt hi02)]; exact hsOk i hiLt0
  · rw [sTriples_succ, sTriples_succ, evAccSum_snoc, evAccSum_snoc]
    have hpre : sTriples stk' sp = sTriples sW sp := by
      dsimp [stk']
      rw [sTriples_congr _ _ _ _ (Nat.le_add_right _ 3),
        sTriples_congr _ _ _ _ (Nat.le_add_right _ 2),
        sTriples_congr _ _ _ _ (Nat.le_add_right _ 1), sTriples_congr _ _ _ _ (Nat.le_refl _)]
    have hg0 : stk'.getD (2 * sp) 0#64 = packTids l0 r0 := by
      dsimp [stk']; rw [cpc_getD_set_ne hne03, cpc_getD_set_ne hne02,
        cpc_getD_set_ne hne01, cpc_getD_set_eq h0S]
    have hg1 : stk'.getD (2 * sp + 1) 0#64 = sc0 := by
      dsimp [stk']; rw [cpc_getD_set_ne hne13, cpc_getD_set_ne hne12,
        cpc_getD_set_eq ((List.length_set ..).symm ▸ h1S)]
    have hg2 : stk'.getD (2 * (sp + 1)) 0#64 = packTids l1 r1 := by
      dsimp [stk']; rw [h2eq, cpc_getD_set_ne hne23,
        cpc_getD_set_eq (((List.length_set ..).trans (List.length_set ..)).symm ▸ h2S)]
    have hg3 : stk'.getD (2 * (sp + 1) + 1) 0#64 = sc1 := by
      dsimp [stk']; rw [h3eq, cpc_getD_set_eq (((List.length_set ..).trans
        ((List.length_set ..).trans (List.length_set ..))).symm ▸ h3S)]
    rw [hpre, hg0, hg1, hg2, hg3, packTids_lo32, packTids_hi32, packTids_lo32, packTids_hi32,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans l0.isLt (d_true rfl)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r0.isLt (d_true rfl)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans l1.isLt (d_true rfl)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r1.isLt (d_true rfl)), BitVec.add_assoc]
private theorem acc_carve0 {sp0 : BitVec 64} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hsF :
    sp0.toNat + 1024 + 24 * cap < 2 ^ 64) (hm : (region sp0 768 ⋆ region (sp0 + 800#64) 224 ⋆ R)
    m) : (sp0 + 512#64).toNat + 256 < 2 ^ 64 ∧ (sp0 + 768#64).toNat + 24 < 2 ^ 64 ∧
    (sp0 + 800#64).toNat + 24 < 2 ^ 64 ∧ ∃ stk0 : List (BitVec 64), stk0.length = 64 ∧
    ∃ u0 u1 u2 : BitVec 64, (array (t := i64) sp0 stk0 ⋆ region (sp0 + 512#64) 256 ⋆
    array (t := i64) (sp0 + 800#64) [u0, u1, u2] ⋆ region (sp0 + 824#64) 200 ⋆ R) m := by
  have h1024 : sp0.toNat + 1024 < 2 ^ 64 := lt_add_r hsF
  have h1 : (sp0 + 512#64).toNat + 256 < 2 ^ 64 := by
    rw [bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (d_true rfl : 512 ≤ 1024) _) h1024)]
    change sp0.toNat + 512 + 256 < 2 ^ 64
    exact Nat.lt_of_le_of_lt (Nat.add_assoc sp0.toNat 512 256 ▸
      Nat.add_le_add_left (d_true rfl : 512 + 256 ≤ 1024) _) h1024
  have h2 : (sp0 + 768#64).toNat + 24 < 2 ^ 64 := by
    rw [bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (d_true rfl : 768 ≤ 1024) _) h1024)]
    change sp0.toNat + 768 + 24 < 2 ^ 64
    exact Nat.lt_of_le_of_lt (Nat.add_assoc sp0.toNat 768 24 ▸
      Nat.add_le_add_left (d_true rfl : 768 + 24 ≤ 1024) _) h1024
  have h800 : (sp0 + 800#64).toNat + 224 < 2 ^ 64 := by
    rw [bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (d_true rfl : 800 ≤ 1024) _) h1024)]
    change sp0.toNat + 800 + 224 < 2 ^ 64
    exact Nat.lt_of_le_of_lt (Nat.add_assoc sp0.toNat 800 224 ▸
      Nat.add_le_add_left (d_true rfl : 800 + 224 ≤ 1024) _) h1024
  have h3 : (sp0 + 800#64).toNat + 24 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (d_true rfl : 24 ≤ 224) _) h800
  have hm0 : (region sp0 768 ⋆ (region (sp0 + 800#64) 224 ⋆ R)) m := by fperm hm
  obtain ⟨stk0, hstk0L, hmC1⟩ :=
    region_carve_array64_frame (cnt := 64) (d_true rfl) (d_true rfl) hm0
  rw [bvp_arr64_eq, show BitVec.ofNat 64 (8 * 64) = 512#64 from rfl,
    show 768 - 8 * 64 = 256 from rfl] at hmC1
  have hmR2 : (region (sp0 + 800#64) 224 ⋆ (array (t := i64) sp0 stk0 ⋆ region (sp0 + 512#64) 256
      ⋆ R)) m := by fperm hmC1
  obtain ⟨tmp2, htmp2L, hmC2⟩ :=
    region_carve_array64_frame (cnt := 3) (d_true rfl) (d_true rfl) hmR2
  rw [bvp_arr64_eq, show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl,
    show 224 - 8 * 3 = 200 from rfl, show (sp0 + 800#64) + 24#64 = sp0 + 824#64 by
    rw [BitVec.add_assoc]; rfl] at hmC2
  cases tmp2 with
  | nil => exact absurd htmp2L (d_true rfl)
  | cons u0 r1 => cases r1 with
    | nil => exact absurd htmp2L (d_true rfl)
    | cons u1 r2 => cases r2 with
      | nil => exact absurd htmp2L (d_true rfl)
      | cons u2 r3 => cases r3 with
        | nil => exact ⟨h1, h2, h3, stk0, hstk0L, u0, u1, u2, (by fperm hmC2)⟩
        | cons _ _ => exact absurd htmp2L (d_true rfl)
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
    array (t := i64) (sp0 + 1024#64) aW ⋆ F) (by fperm hm')
  have h2 := acc_uncarve2 (sp0 := sp0) (u0 := u0) (u1 := u1) (u2 := u2) (m := m')
    (R := bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region sp0 768 ⋆
      array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, tm3] ⋆ array (t := i64) (sp0 + 1024#64) aW ⋆
      F) (by fperm h1)
  fperm h2
private theorem acc_init {d : DagView} {w : Nat} {rT : BitVec 32} {sign : BitVec 64} {stk0 : List
    (BitVec 64)} (hstk0L : stk0.length = 64) (hrLt : rT.toNat < d.nNodes) (hrS : d.nodeSortExt
    rT.toNat = .bv w) :
    let stkInit := (stk0.set 0 (packTids rT 0xFFFFFFFF#32)).set 1 sign
    (∀ i < (1#64 : BitVec 64).toNat, AccEntryOk d w (stkInit.getD (2 * i) 0#64)) ∧
    ∀ val : Nat → BitVec w, evAccSum val (sTriples stkInit (1#64 : BitVec 64).toNat) =
      sign.truncate w * val rT.toNat := by
  intro stkInit; refine ⟨fun i hi => ?_, fun val => ?_⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    dsimp only [stkInit]
    rw [Nat.mul_zero, cpc_getD_set_ne (d_true rfl), cpc_getD_set_eq (hstk0L.symm ▸ d_true rfl)]
    exact accEntryOk_pack ⟨hrLt, hrS⟩ (Or.inl rfl)
  · dsimp only [stkInit]; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, sTriples_succ]
    change evAccSum val ([] ++ _) = _; rw [List.nil_append]; unfold evAccSum
    rw [List.foldl_cons, List.foldl_nil, BitVec.zero_add, Nat.mul_zero,
      cpc_getD_set_ne (d_true rfl), cpc_getD_set_eq (hstk0L.symm ▸ d_true rfl),
      cpc_getD_set_eq (by simp [hstk0L]), packTids_lo32, packTids_hi32,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rT.isLt (d_true rfl)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (d_true rfl : (0xFFFFFFFF#32).toNat < 2 ^ 64)]
    change sign.truncate w * val rT.toNat * accFac val noneId.toNat = _
    rw [accFac_none, BitVec.mul_one]
private theorem acc_leaf {w cap acc : Nat} {env : Nat → BitVec w} {aW : List (BitVec 64)} {scBv cM
    m0M m1M : BitVec 64} {vt goalRhs sumRest : BitVec w} (hw : ValidWidth w) (haccLt : acc < cap)
    (hsoaL : aW.length = 3 * cap) (hmEv : evalTerm env ⟨cM, m0M, m1M⟩ = vt) (hsplit : evalPoly env
    (termsSlice aW cap 0 acc) + (sumRest + scBv.truncate w * vt * 1#w) = goalRhs) : evalPoly env
    (termsSlice (((aW.set acc (scBv * cM)).set (cap + acc) m0M).set (2 * cap + acc) m1M) cap 0 (acc
    + 1)) + sumRest = goalRhs := by
  rw [ts_wr_snoc aW cap acc (scBv * cM) m0M m1M haccLt (hsoaL.symm ▸ Nat.le_refl _), evalPoly_snoc]
  have ht : evalTerm env ⟨scBv * cM, m0M, m1M⟩ = scBv.truncate w * vt := by
    rw [← hmEv]; unfold evalTerm; dsimp only
    rw [truncate_mul (validWidth_le64 hw), BitVec.mul_assoc]
  rw [BitVec.mul_one] at hsplit; rw [ht, ← hsplit, BitVec.add_assoc, BitVec.add_comm sumRest]
private theorem acc_leaf2 {w cap acc : Nat} {env : Nat → BitVec w} {aW : List (BitVec 64)}
    {scBv c1 l0 l1 c2 r0 r1 : BitVec 64} {v1 v2 goalRhs sumRest : BitVec w} (hw : ValidWidth w)
    (haccLt : acc < cap) (hsoaL : aW.length = 3 * cap)
    (hm1V : monomValid l0 l1) (hm2V : monomValid r0 r1)
    (hm1Ev : evalTerm env ⟨c1, l0, l1⟩ = v1) (hm2Ev : evalTerm env ⟨c2, r0, r1⟩ = v2)
    (hsplit : evalPoly env (termsSlice aW cap 0 acc) + (sumRest + scBv.truncate w * v1 * v2) =
      goalRhs) :
    evalPoly env (termsSlice (((aW.set acc ((scBv * c1) * c2)).set (cap + acc) (l0 + r0)).set
      (2 * cap + acc) (l1 + r1)) cap 0 (acc + 1)) + sumRest = goalRhs := by
  rw [ts_wr_snoc aW cap acc ((scBv * c1) * c2) (l0 + r0) (l1 + r1) haccLt
        (hsoaL.symm ▸ Nat.le_refl _),
    evalPoly_snoc]
  have ht : evalTerm env ⟨(scBv * c1) * c2, l0 + r0, l1 + r1⟩ = scBv.truncate w * v1 * v2 := by
    rw [← hm1Ev, ← hm2Ev]; unfold evalTerm; dsimp only
    rw [truncate_mul (validWidth_le64 hw), truncate_mul (validWidth_le64 hw),
      evalMonom_add l0 l1 r0 r1 hm1V hm2V env]
    rw [BitVec.mul_assoc, BitVec.mul_assoc, BitVec.mul_assoc, BitVec.mul_assoc]
    congr 1; rw [← BitVec.mul_assoc (c2.truncate w), BitVec.mul_comm (c2.truncate w),
      BitVec.mul_assoc]
  rw [ht, ← hsplit, BitVec.add_assoc, BitVec.add_comm sumRest]
private theorem scNeg_mul {w : Nat} (hw : ValidWidth w) (scBv : BitVec 64) (x : BitVec w) : (scBv *
    0xFFFFFFFFFFFFFFFF#64).truncate w * x = scBv.truncate w * -x := by
  rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw)]
  simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]
private theorem acc_pop {d : DagView} {w cap : Nat} {sW aW aW0 : List (BitVec 64)} {spB sp1 aB aL0
    sign : BitVec 64} {rT : BitVec 32} {vmT : List UInt32} (htotN32 : d.nNodes < 2 ^ 32)
    (_hspLe : spB.toNat ≤ 32) (hspPos : 0 < spB.toNat) (hsp1Nat : sp1.toNat = spB.toNat - 1)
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
  rcases hsOk sp1.toNat (hsp1Nat.symm ▸ bvp_sub1_lt hspPos) with ⟨ht1Lt, ht1S, ht2Ok⟩
  have h1N := pk_lo_toNat (sW.getD (2 * sp1.toNat) 0#64)
  have h2N := pk_hi_toNat (sW.getD (2 * sp1.toNat) 0#64)
  have _ := htotN32
  have hspBEq : spB.toNat = sp1.toNat + 1 := (Nat.sub_add_cancel hspPos).symm ▸ hsp1Nat ▸ rfl
  refine ⟨hg0, hg1, by rwa [h1N], by rwa [h1N], by rwa [h2N], fun val hHom => ?_⟩
  have h := hinv val hHom
  rw [hspBEq, sTriples_succ, evAccSum_snoc, ← h1N, ← h2N] at h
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
    soa ⋆ F)) m := by unfold cpcBufs; simp only [↓reduceIte]; fperm hm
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
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by fperm hm
private theorem acc_hm_tmp0 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes wP st.toBytes ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
      bytes iP in0 ⋆ bytes cP cert ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m) :
    (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) sp0 stk ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accRbase]; fperm hm
private theorem acc_hm_stk0 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) sp0 stk ⋆ array
      (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    (array (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by fperm hm
private theorem acc_hm_fullmem {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array
      (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem, accRbase] at *; fperm hm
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
  dsimp only [accRbase] at hm; fperm hm
private theorem acc_hm_cl {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (bytes cP cert ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆
      bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; fperm hm
private theorem acc_hm_bl {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (cpcBufs true iP in0 cP cert ⋆ (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆
      bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ array (t := i64)
      (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; unfold cpcBufs; simp only [↓reduceIte]
  fperm hm
private theorem acc_hm_mon1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 768#64) [a, b, c0] ⋆ (array (t := i64) (sp0 + 768#64 + 24#64) [d0]
      ⋆ array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      region (sp0 + 824#64) 200 ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; rw [tmp4_eq (sp0 + 768#64) a b c0 d0] at hm
  fperm hm
private theorem acc_hm_of_mon1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 768#64) [a, b, c0] ⋆ (array (t := i64) (sp0 + 768#64 + 24#64) [d0]
      ⋆ array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      region (sp0 + 824#64) 200 ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem]; rw [tmp4_eq (sp0 + 768#64) a b c0 d0]; fperm hm
private theorem acc_hm_mon2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ (array (t := i64) sp0 stk ⋆ array (t := i64)
      (sp0 + 768#64) [a, b, c0, d0] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m := by
  dsimp only [accFullMem] at hm; fperm hm
private theorem acc_hm_of_mon2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes iP in0 ⋆ bytes cP cert ⋆ bytes wP st.toBytes ⋆ region (sp0 + 512#64) 256 ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ (array (t := i64) sp0 stk ⋆ array (t := i64)
      (sp0 + 768#64) [a, b, c0, d0] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem]; fperm hm
private theorem acc_hm_full_soa {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem, accRbase] at *; fperm hm
private theorem acc_hm_full_soa2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m := by
  dsimp only [accFullMem, accRbase] at *; fperm hm
private theorem acc_hm_tmp1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) (sp0 + 1024#64) soa ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; fperm hm
private theorem acc_hm_soa1 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; fperm hm
private theorem acc_hm_tmp2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) (sp0 + 800#64) [q0, q1,
      q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; fperm hm
private theorem acc_hm_tmp2b {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0,
      d0] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; fperm hm
private theorem acc_hm_soa2 {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) (sp0 + 1024#64) soa ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) sp0 stk ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; fperm hm
private theorem acc_hm_stkl {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : accFullMem sp0 iP cP wP in0 cert st F stk a b c0 d0 q0 q1 q2 soa m) :
    (array (t := i64) sp0 stk ⋆ (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ array (t := i64) (sp0 + 1024#64) soa ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m := by
  dsimp only [accFullMem, accRbase] at hm ⊢; fperm hm
private theorem acc_hm_end {sp0 iP cP wP : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {stk soa : List (BitVec 64)} {a b c0 d0 q0 q1 q2 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆ (array (t := i64) (sp0 + 1024#64) soa ⋆
      array (t := i64) sp0 stk ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
      accRbase sp0 iP cP wP in0 cert st F)) m) :
    (array (t := i64) sp0 stk ⋆ region (sp0 + 512#64) 256 ⋆ bytes iP in0 ⋆ bytes cP cert ⋆
      bytes wP st.toBytes ⋆ array (t := i64) (sp0 + 768#64) [a, b, c0, d0] ⋆
      array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆ region (sp0 + 824#64) 200 ⋆
      array (t := i64) (sp0 + 1024#64) soa ⋆ F) m := by
  dsimp only [accRbase] at *; fperm hm
private noncomputable def mkVarLoop (nvB vmP : Val i64) (tid : Val i32)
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
  unfold mkVarLoop; fsteps_straight
  refine wp_loop_inv (ts := [i32, i64]) (fun p mlV => mlV = ml ∧ p.2.1.toNat ≤ nvB.toNat)
    (fun p _ => nvB.toNat - p.2.1.toNat)
    (fun Jv hJv => by fsteps_straight; exact hJv (0#32, 0#64, ()) ml ⟨rfl, Nat.zero_le _⟩)
    (fun Jv p mlV hInvV ihV => ?_)
  rcases p with ⟨isVarC, vC, ⟨⟩⟩; rcases hInvV with ⟨hmlV, hvLe⟩
  subst mlV; fsteps_straight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => by exact hk (isVarC, vC, ()))
  have hvLt : vC.toNat < nvB.toNat := by
    dsimp [Arg.val] at hvLtB; simpa [BitVec.ult] using hvLtB
  have hv16 : vC.toNat < 16 := Nat.lt_of_lt_of_le hvLt hnv16
  have hvo := bvp_vm_off4 (vC := vC) hv16
  have hvoBnd : vmO + 4 * (1 + vC.toNat) + 4 ≤ cert.length := by
    have h1 : 4 * (1 + vC.toNat) + 4 = 4 * (1 + (vC.toNat + 1)) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.add_assoc]
    rw [Nat.add_assoc, h1]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.add_le_add_left (Nat.succ_le_of_lt hvLt) 1)) vmO) hvmB
  c0_hstep_nobound; fsteps_straight; c0_hcall hAux32
  refine ⟨cP, cert, vmO, _, hvmP, hcF, hvo.symm ▸ hvoBnd, hmCL, ?_⟩; dsimp only; fsteps_straight
  refine wp_jnz_split'
    (fun _ => by
      c0_hfast_nobound
      exact ihV (1#32, nvB, ()) ml (by dsimp only; rw [Nat.sub_self]; exact Nat.sub_pos_of_lt hvLt)
        ⟨rfl, Nat.le_refl _⟩)
    (fun _ => by
      c0_hfast_nobound
      have hv1 : (vC + 1#64).toNat = vC.toNat + 1 :=
        bvp_bv64_succ hv16 (d_true rfl)
      exact ihV (isVarC, vC + 1#64, ()) ml (by dsimp only; rw [hv1]; exact bvp_sub_succ_lt hvLt)
        ⟨rfl, hv1.symm ▸ Nat.succ_le_of_lt hvLt⟩)

private noncomputable def mkLeaf1 (wP vmP nvB cB aB sp0 scBv : Val i64) (t1V : Val i32)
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
  fsteps_straight; c0_hcall hMonom
  refine ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aSy, aN, st, vmO, w, tm0, tm1,
    tm2, _, hctx, hstEq, hw, hvmP, hvmO, ht1Lt, ht1S, hstkFit, houtFit, hmMon, ?_⟩
  intro rcM cM m0M m1M m1 hrc01 hm1 hmonOk
  have hm1Full := acc_hm_of_mon1 hm1
  dsimp only
  fguard_ok (hrF sW aW cM m0M m1M tm3 q0 q1 q2 m1 hstkL hsoaL hm1Full) => hrcNe0
  have hrc1 : rcM = 1#64 := hrc01.resolve_left hrcNe0
  have hmTmp1 := acc_hm_tmp1 hm1Full; have hmSoa1 := acc_hm_soa1 hm1Full
  obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30 haLt
  rcases bvp_lt_cap3 haLt (Nat.le_of_eq hsoaL.symm) with ⟨hl0, hl1, hl2⟩
  fsteps_straight; refine wp_ld64 (sp0 + 768#64) 0 (by simp) hmTmp1 (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_zero]
  fsteps_straight; refine bvp_wp_st64 (sp0 + 1024#64) aB.toNat hl0 hmSoa1
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx0) fun m2a hm2a => ?_
  let soa1a := aW.set aB.toNat (scBv * cM)
  change (array (t := i64) (sp0 + 1024#64) soa1a ⋆ _) m2a at hm2a
  have hmTmp2a : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64) (sp0 +
    1024#64) soa1a ⋆ array (t := i64) sp0 sW ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
    accRbase sp0 iP cP wP in0 cert st F)) m2a := by fperm hm2a
  fsteps_straight; refine wp_ld64 (sp0 + 768#64) 1 (by simp) hmTmp2a (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  fsteps_straight
  refine bvp_wp_st64 (sp0 + 1024#64) (cB.toNat + aB.toNat) ((List.length_set ..).symm ▸ hl1)
    hm2a (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx1) fun m2b hm2b => ?_
  let soa1b := soa1a.set (cB.toNat + aB.toNat) m0M
  change (array (t := i64) (sp0 + 1024#64) soa1b ⋆ _) m2b at hm2b
  have hmTmp2b : (array (t := i64) (sp0 + 768#64) [cM, m0M, m1M, tm3] ⋆ (array (t := i64) (sp0 +
    1024#64) soa1b ⋆ array (t := i64) sp0 sW ⋆ array (t := i64) (sp0 + 800#64) [q0, q1, q2] ⋆
    accRbase sp0 iP cP wP in0 cert st F)) m2b := by fperm hm2b
  fsteps_straight; refine wp_ld64 (sp0 + 768#64) 2 (by simp) hmTmp2b (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  fsteps_straight; refine bvp_wp_st64 (sp0 + 1024#64) (2 * cB.toNat + aB.toNat)
    (((List.length_set ..).trans (List.length_set ..)).symm ▸ hl2) hm2b
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx2) fun m2 hm2 => ?_
  let soa' := soa1b.set (2 * cB.toNat + aB.toNat) m1M
  change (array (t := i64) (sp0 + 1024#64) soa' ⋆ _) m2 at hm2
  exact hk cM m0M m1M m2 (acc_hm_full_soa hm2) (hmonOk hrc1).2

private noncomputable def mkLeaf2 (wP vmP nvB cB aB sp0 scBv : Val i64) (t1V t2V : Val i32)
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
  fsteps_straight; c0_hcall hMonom
  refine ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aSy, aN, st, vmO, w, q0, q1,
    q2, _, hctx, hstEq, hw, hvmP, hvmO, ht1Lt, ht1S, hstkFit, hout2Fit, hmMon1, ?_⟩
  intro rc1 c1 l0 l1 m1 hrc1_01 hm1 hmon1Ok
  have hm1Full := acc_hm_of_mon2 hm1
  dsimp only
  fguard_ok (hrF sW aW tm0 tm1 tm2 tm3 c1 l0 l1 m1 hstkL hsoaL hm1Full) => hrc1Ne0
  have hrc1 : rc1 = 1#64 := hrc1_01.resolve_left hrc1Ne0
  obtain ⟨hm1V, hm1Ev⟩ := hmon1Ok hrc1
  have hmMon2 := acc_hm_mon1 hm1Full
  fsteps_straight; c0_hcall hMonom
  refine ⟨wfMode, iP, iL, cP, cL, wL, in0, cert, p, rom, c, aS, aSy, aN, st, vmO, w, tm0, tm1,
    tm2, _, hctx, hstEq, hw, hvmP, hvmO, ht2Lt, ht2S, hstkFit, houtFit, hmMon2, ?_⟩
  intro rc2 c2 r0 r1 m2 hrc2_01 hm2 hmon2Ok
  have hm2Full := acc_hm_of_mon1 hm2
  dsimp only
  fguard_ok (hrF sW aW c2 r0 r1 tm3 c1 l0 l1 m2 hstkL hsoaL hm2Full) => hrc2Ne0
  have hrc2 : rc2 = 1#64 := hrc2_01.resolve_left hrc2Ne0
  obtain ⟨hm2V, hm2Ev⟩ := hmon2Ok hrc2
  have hrFL2 : Q (0xFFFFFFFFFFFFFFFF#64, ()) m2 :=
    hrF sW aW c2 r0 r1 tm3 c1 l0 l1 m2 hstkL hsoaL hm2Full
  have hmTmp2 := acc_hm_tmp2 hm2Full; have hmTmp2b := acc_hm_tmp2b hm2Full
  fsteps_straight; refine wp_ld64 (sp0 + 800#64) 1 (by simp) hmTmp2b (by dsimp [Arg.val]) ?_
  fsteps_straight; refine wp_ld64 (sp0 + 768#64) 1 (by simp) hmTmp2 (by dsimp [Arg.val]) ?_
  fsteps_straight; refine wp_ld64 (sp0 + 800#64) 2 (by simp) hmTmp2b (by dsimp [Arg.val]) ?_
  fsteps_straight; refine wp_ld64 (sp0 + 768#64) 2 (by simp) hmTmp2 (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; fguard_ok hrFL2
  have hmSoa2 := acc_hm_soa2 hm2Full
  obtain ⟨hidx0, hidx1, hidx2⟩ := acc_idx3 hc30 haLt
  rcases bvp_lt_cap3 haLt (Nat.le_of_eq hsoaL.symm) with ⟨hl0, hl1, hl2⟩
  fsteps_straight; refine wp_ld64 (sp0 + 800#64) 0 (by simp) hmTmp2b (by dsimp [Arg.val]) ?_
  fsteps_straight; refine wp_ld64 (sp0 + 768#64) 0 (by simp) hmTmp2 (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_zero]
  fsteps_straight; refine bvp_wp_st64 (sp0 + 1024#64) aB.toNat hl0 hmSoa2
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx0) fun m3a hm3a => ?_
  let soa2a := aW.set aB.toNat ((scBv * c1) * c2)
  fsteps_straight
  refine bvp_wp_st64 (sp0 + 1024#64) (cB.toNat + aB.toNat) ((List.length_set ..).symm ▸ hl1)
    hm3a (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx1) fun m3b hm3b => ?_
  let soa2b := soa2a.set (cB.toNat + aB.toNat) (l0 + r0)
  fsteps_straight
  refine bvp_wp_st64 (sp0 + 1024#64) (2 * cB.toNat + aB.toNat)
    (((List.length_set ..).trans (List.length_set ..)).symm ▸ hl2) hm3b
    (by dsimp only [Arg.val]; exact congrArg (_ + ·) hidx2) fun m3 hm3 => ?_
  let soa' := soa2b.set (2 * cB.toNat + aB.toNat) (l1 + r1)
  change (array (t := i64) (sp0 + 1024#64) soa' ⋆ _) m3 at hm3
  exact hk c1 l0 l1 c2 r0 r1 m3 (acc_hm_full_soa2 hm3) hm1V hm2V hm1Ev hm2Ev

private noncomputable def mkPush2R (sub : Bool) (sp0 sp1 scBv : Val i64) (t1V : Val i32)
    (t2Addr : Val i64)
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
  have hsp1Lt : sp1.toNat + 1 < 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) _) hsp2Le
  have hspLt : sp1.toNat < 32 := Nat.lt_trans (Nat.lt_succ_self _) hsp1Lt
  rcases bvp_mul2_lt hspLt with ⟨h0L, h1L⟩
  rcases bvp_mul2_lt hsp1Lt with ⟨h2L, h3L⟩
  have h2eq : 2 * (sp1.toNat + 1) = 2 * sp1.toNat + 2 := Nat.mul_succ 2 _
  have h3eq : 2 * (sp1.toNat + 1) + 1 = 2 * sp1.toNat + 3 := congrArg (· + 1) h2eq
  have h0S : 2 * sp1.toNat < sW.length := hstkL.symm ▸ h0L
  have h1S : 2 * sp1.toNat + 1 < sW.length := hstkL.symm ▸ h1L
  have h2S : 2 * sp1.toNat + 2 < sW.length := hstkL.symm ▸ h2eq ▸ h2L
  have h3S : 2 * sp1.toNat + 3 < sW.length := hstkL.symm ▸ h3eq ▸ h3L
  rcases acc_shl1 (sp1 := sp1) hspLt with ⟨hsh0, hsh1, hsh2, hsh3⟩
  have hmStkL := acc_hm_stkl hmL; let raw2 := rawNodeRec in0 cert t2
  unfold mkPush2R; fsteps_straight; refine bvp_ld_a0 hmN rfl ?_
  rw [ha0Eq]; fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat) h0S hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
  fsteps_straight
  refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) ((List.length_set ..).symm ▸ h1S) hm1a
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1b hm1b => ?_
  obtain ⟨_, hmNb⟩ := refoc_node hdag ht2Lt hm1b
  fsteps_straight; refine bvp_ld_a1 hmNb rfl ?_
  rw [ha1Eq]; fsteps_straight
  refine bvp_wp_st64 sp0 (2 * sp1.toNat + 2)
    (((List.length_set ..).trans (List.length_set ..)).symm ▸ h2S) hm1b
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh2) fun m1c hm1c => ?_
  have h3S' : 2 * sp1.toNat + 3 < (((sW.set (2 * sp1.toNat) (packTids t1 a0)).set
      (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2) (packTids t1 a1)).length :=
    ((List.length_set ..).trans ((List.length_set ..).trans (List.length_set ..))).symm ▸ h3S
  cases sub
  · fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) h3S' hm1c
      (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh3) fun m1 hm1 => ?_
    let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 a0)).set (2 * sp1.toNat + 1) scBv).set
      (2 * sp1.toNat + 2) (packTids t1 a1)).set (2 * sp1.toNat + 3) scBv
    change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
    exact hk m1 (acc_hm_fullmem hm1)
  · fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) h3S' hm1c
      (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh3) fun m1 hm1 => ?_
    let sc2 := scBv * 0xFFFFFFFFFFFFFFFF#64
    let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 a0)).set (2 * sp1.toNat + 1) scBv).set
      (2 * sp1.toNat + 2) (packTids t1 a1)).set (2 * sp1.toNat + 3) sc2
    change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
    exact hk m1 (acc_hm_fullmem hm1)

private noncomputable def mkPush2L (sub : Bool) (sp0 sp1 scBv : Val i64) (t2V : Val i32)
    (t1Addr : Val i64)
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
  have hsp1Lt : sp1.toNat + 1 < 32 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) _) hsp2Le
  have hspLt : sp1.toNat < 32 := Nat.lt_trans (Nat.lt_succ_self _) hsp1Lt
  rcases bvp_mul2_lt hspLt with ⟨h0L, h1L⟩
  rcases bvp_mul2_lt hsp1Lt with ⟨h2L, h3L⟩
  have h2eq : 2 * (sp1.toNat + 1) = 2 * sp1.toNat + 2 := Nat.mul_succ 2 _
  have h3eq : 2 * (sp1.toNat + 1) + 1 = 2 * sp1.toNat + 3 := congrArg (· + 1) h2eq
  have h0S : 2 * sp1.toNat < sW.length := hstkL.symm ▸ h0L
  have h1S : 2 * sp1.toNat + 1 < sW.length := hstkL.symm ▸ h1L
  have h2S : 2 * sp1.toNat + 2 < sW.length := hstkL.symm ▸ h2eq ▸ h2L
  have h3S : 2 * sp1.toNat + 3 < sW.length := hstkL.symm ▸ h3eq ▸ h3L
  rcases acc_shl1 (sp1 := sp1) hspLt with ⟨hsh0, hsh1, hsh2, hsh3⟩
  have hmStkL := acc_hm_stkl hmL; let raw1 := rawNodeRec in0 cert t1
  unfold mkPush2L; fsteps_straight; refine bvp_ld_a0 hmN rfl ?_
  rw [ha0Eq]; fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat) h0S hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
  fsteps_straight
  refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) ((List.length_set ..).symm ▸ h1S) hm1a
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1b hm1b => ?_
  obtain ⟨_, hmNb⟩ := refoc_node hdag ht1Lt hm1b
  fsteps_straight; refine bvp_ld_a1 hmNb rfl ?_
  rw [ha1Eq]; fsteps_straight
  refine bvp_wp_st64 sp0 (2 * sp1.toNat + 2)
    (((List.length_set ..).trans (List.length_set ..)).symm ▸ h2S) hm1b
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh2) fun m1c hm1c => ?_
  have h3S' : 2 * sp1.toNat + 3 < (((sW.set (2 * sp1.toNat) (packTids a0 t2)).set
      (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2) (packTids a1 t2)).length :=
    ((List.length_set ..).trans ((List.length_set ..).trans (List.length_set ..))).symm ▸ h3S
  cases sub
  · fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) h3S' hm1c
      (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh3) fun m1 hm1 => ?_
    let stk' := (((sW.set (2 * sp1.toNat) (packTids a0 t2)).set (2 * sp1.toNat + 1) scBv).set
      (2 * sp1.toNat + 2) (packTids a1 t2)).set (2 * sp1.toNat + 3) scBv
    change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
    exact hk m1 (acc_hm_fullmem hm1)
  · fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat + 3) h3S' hm1c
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
      F) (by fperm hm)
  let FullMem := accFullMem sp0 iP cP wP in0 cert st F
  have hmSt0 := acc_hm_st0 hmCarv; have hmTmp0 := acc_hm_tmp0 hmSt0
  have hmStk0 := acc_hm_stk0 hmTmp0
  fsplit_wp accMainSlice_eq
  refine wp_let_tail2 fun kT2Eq kT2Ne hkT2Eq hkT2Ne => ?_
  unfold accMainSlice; fsteps_straight; refine wp_load_state_0 hmSt0 rfl ?_
  fsteps_straight; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  fsteps_straight; rw [hstCert]; fsteps_straight
  refine wp_ld64 (sp0 + 768#64) 3 (by simp) hmTmp0 (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; fsteps_straight
  refine bvp_wp_st64 sp0 0 (hstk0L.symm ▸ d_true rfl) hmStk0 (by dsimp [Arg.val]) fun m0a hm0a => ?_
  fsteps_straight
  refine bvp_wp_st64 sp0 1 (by simp [hstk0L]) hm0a (by dsimp [Arg.val]) fun m0 hm0 => ?_
  let stkInit := (stk0.set 0 (packTids rT 0xFFFFFFFF#32)).set 1 sign
  change (array (t := i64) sp0 stkInit ⋆ _) m0 at hm0
  have hmSt_m0 := acc_hm_st_m0 hm0
  fsteps_straight
  refine wp_load_state_u32 108 hmSt_m0 (congrArg (_ + ·) rfl) (d_true rfl) st.slice_total_nodes ?_
  rw [hsTN]; fsteps_straight
  refine wp_loop_inv (ts := [i64, i64, i64]) (fun p ml =>
      p.2.1.toNat ≤ 32 ∧ aL0.toNat ≤ p.1.toNat ∧ p.1.toNat ≤ cB.toNat ∧
      ∃ (sW aW : List (BitVec 64)) (tm0 tm1 tm2 tm3 q0 q1 q2 : BitVec 64), sW.length = 64 ∧
        aW.length = 3 * cB.toNat ∧ FullMem sW tm0 tm1 tm2 tm3 q0 q1 q2 aW ml ∧
        (∀ i < p.2.1.toNat, AccEntryOk d w (sW.getD (2 * i) 0#64)) ∧
        ∀ val : Nat → BitVec w, IsBvHom d w val → let env := fun v => val (vmT.getD v 0).toNat
          evalPoly env (termsSlice aW cB.toNat 0 p.1.toNat) +
            evAccSum val (sTriples sW p.2.1.toNat) =
            evalPoly env (termsSlice aW0 cB.toNat 0 aL0.toNat) + sign.truncate w * val rT.toNat)
    (fun p _ => p.2.2.1.toNat)
    (fun J hJ => by
      fsteps_straight; obtain ⟨hok0, hev0⟩ := acc_init (sign := sign) hstk0L hrLt hrS
      exact hJ (aL0, 1#64, _, ()) m0 ⟨d_true rfl, Nat.le_refl _, hacc0Le, stkInit, aW0, t0, t1, t2,
        aL0, u0, u1, u2, by simp [stkInit, hstk0L], hsoa0L, acc_hm_fullmem hm0,
        hok0, fun val _ => by dsimp only [stkInit]; rw [hev0 val]⟩)
    (fun J p ml hInv ih => ?_)
  rcases p with ⟨aB, spB, bB, ⟨⟩⟩
  rcases hInv with ⟨hspLe, haccGe0, haccLeCap, sW, aW, tm0, tm1, tm2, tm3, q0, q1, q2,
    hstkL, hsoaL, hmL, hsOk, hinv⟩
  have hrF : ∀ (stk' soa' : List (BitVec 64)) (tm0' tm1' tm2' tm3' q0' q1' q2' : BitVec 64)
    (m' : Mem 64), stk'.length = 64 → soa'.length = 3 * cB.toNat →
    FullMem stk' tm0' tm1' tm2' tm3' q0' q1' q2' soa' m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m' :=
    fun stk' soa' tm0' tm1' tm2' tm3' q0' q1' q2' m' hsL hsoa' hm' =>
      hQ 0xFFFFFFFFFFFFFFFF#64 tm0' tm1' tm2' tm3' soa' m' hsoa' (acc_uncarve_all stk' soa' tm0'
        tm1' tm2' tm3' q0' q1' q2' m' hsL hm') (fun h => absurd rfl h)
  have hrFL : Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
    hrF sW aW tm0 tm1 tm2 tm3 q0 q1 q2 ml hstkL hsoaL hmL
  fsteps_straight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
    (fun _ _ m' hm' => by
      subst m'; (try dsimp only [Blocks.get]); fguard_ok hrFL => hsp0B
      have hsp0 : spB.toNat = 0 := by rw [hsp0B]; rfl
      have hmTmpL := acc_hm_tmp1 hmL
      fsteps_straight; refine bvp_wp_st64 (sp0 + 768#64) 3 (by simp) hmTmpL (by dsimp [Arg.val])
        fun m1 hm1 => ?_
      change (array (t := i64) (sp0 + 768#64) [tm0, tm1, tm2, aB] ⋆ _) m1 at hm1; fsteps_straight
      refine hQ aB tm0 tm1 tm2 aB aW m1 hsoaL (acc_uncarve_all sW aW tm0 tm1 tm2 aB q0 q1 q2 m1
        hstkL (acc_hm_end hm1)) fun _ =>
        ⟨rfl, haccGe0, haccLeCap, fun val hHom => ?_⟩
      have h1 := hinv val hHom; rw [hsp0] at h1
      simpa only [sTriples, evAccSum, List.range_zero, List.map_nil, List.foldl_nil,
        BitVec.add_zero] using h1)
    (fun Jexit hJexit => ?_)
  frecipe bvp_gt (hJexit () ml rfl) hspPosB
  frecipe bvp_gt (hJexit () ml rfl) hbudPosB
  let sp1 := spB - 1#64; obtain ⟨hspPos, hbudPos, hsp1Nat, hbud1⟩ := pop_sp
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hspPosB; exact hspPosB)
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hbudPosB; exact hbudPosB)
  change sp1.toNat = spB.toNat - 1 at hsp1Nat
  have hsp1LtSp : sp1.toNat < spB.toNat := hsp1Nat.symm ▸ bvp_sub1_lt hspPos
  have hsp1Lt32 : sp1.toNat < 32 := Nat.lt_of_lt_of_le hsp1LtSp hspLe
  rcases bvp_mul2_lt hsp1Lt32 with ⟨h2sp0, h2sp1⟩
  have h2sp0S : 2 * sp1.toNat < sW.length := hstkL.symm ▸ h2sp0
  have h2sp1S : 2 * sp1.toNat + 1 < sW.length := hstkL.symm ▸ h2sp1
  have hsp1_1 : (sp1 + 1#64).toNat = sp1.toNat + 1 :=
    bvp_bv64_succ hsp1Lt32 (d_true rfl)
  have hsp2Nat : (sp1 + 2#64).toNat = sp1.toNat + 2 :=
    bv64_add_toNat (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hsp1Lt32 2) (d_true rfl))
  have hsOk1 : ∀ i < sp1.toNat, AccEntryOk d w (sW.getD (2 * i) 0#64) :=
    fun i hi => hsOk i (Nat.lt_trans hi hsp1LtSp)
  rcases acc_shl1 (sp1 := sp1) hsp1Lt32 with ⟨hsh0, hsh1, hsh2, hsh3⟩
  have hmStkL := acc_hm_stkl hmL
  fsteps_straight; refine wp_ld64 sp0 (2 * sp1.toNat) h2sp0S hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) ?_
  fsteps_straight; refine wp_ld64 sp0 (2 * sp1.toNat + 1) h2sp1S hmStkL
    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) ?_
  let pk := sW.getD (2 * sp1.toNat) 0#64; let scBv := sW.getD (2 * sp1.toNat + 1) 0#64
  let t1 := BitVec.setWidth 32 (pk &&& 0xFFFFFFFF#64)
  let t2 := BitVec.setWidth 32 (pk >>> (32 : Nat))
  obtain ⟨hg0, hg1, ht1Lt, ht1S, ht2Ok, hiS⟩ := acc_pop htotN32 hspLe hspPos hsp1Nat hsOk hinv
    h2sp0S h2sp1S
  rw [hg0, hg1]; fsteps_straight
  refine acc_wp_var_loop hAux32 t1 hnv16' hvmB' hvmP hcF (acc_hm_cl hmL) (fun _ => ?_)
  obtain ⟨nr1, hnr1⟩ := bvp_nodeRec?_of_lt ht1Lt
  have hnb1 := nodeRec_bounds_of_rawDagCtx hctx ht1Lt hnr1; dsimp only at hnb1
  rcases hnb1 with ⟨_, _, _, _, ha0Eq1, ha1Eq1, _, hopEq1, harEq1, _, _, _, _, _, _, _, _⟩
  have hchSorts1 := bvp_ch_sorts hctx ht1Lt hnr1
  have hmBL := acc_hm_bl hmL
  fsteps_straight; c0_hcall hAddr
  refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact ht1Lt, hmBL, ?_⟩
  obtain ⟨Rnode1, hmN1⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact ht1Lt) hmBL
  let raw1 := rawNodeRec in0 cert t1.toNat
  change (bytes (rawNodeAddr iP cP in0 cert t1.toNat) raw1.toBytes ⋆ Rnode1) ml at hmN1
  dsimp only; fsteps_straight; refine bvp_ld_opar hmN1 (congrArg (_ + ·) rfl) ?_
  fsteps_straight; refine bvp_ld_opar hmN1 (congrArg (_ + ·) rfl) ?_
  fsteps_straight; c0_hstep_nobound
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_)
    (fun JnotAdd hJnotAdd => ?_)
  · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; fsteps_straight
    refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_)
      (fun JnotSub hJnotSub => ?_)
    · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; fsteps_straight
      refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml) (fun _ _ m' hm' => ?_)
        (fun JnotNeg hJnotNeg => ?_)
      · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; fsteps_straight
        refine wp_jnz_split' (fun ht2NoneB => ?_) (fun ht2NeB => ?_)
        · rw [← hkT2Eq]
          have ht2None : t2.toNat = noneId.toNat := by
            have h := beq_iff_eq.mp (by dsimp [Arg.val] at ht2NoneB; exact ht2NoneB)
            exact (congrArg BitVec.toNat h).trans rfl
          c0_hstep_nobound; fsteps_straight
          refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
            (fun _ _ m' hm' => ?_) (fun JnotMul hJnotMul => ?_)
          · subst m'; (try dsimp only [Blocks.get])
            fguard_ok hrFL => haLt; change aB.toNat < cB.toNat at haLt
            refine acc_wp_leaf1 hMonom hctx hstEq hw hvmP hvmO' ht1Lt ht1S hstkMulFit houtFit
              hc30' haLt hstkL hsoaL hmL hrF (fun cM m0M m1M m2 hm2 hmonEv => ?_)
            c0_hfast_nobound; have hacc1 : (aB + 1#64).toNat = aB.toNat + 1 :=
              bvp_bv64_succ (Nat.lt_trans haLt hc30') (d_true rfl)
            refine ih (aB + 1#64, sp1, bB - 1#64, ()) m2 hbud1
              ⟨Nat.le_of_lt hsp1Lt32, hacc1.symm ▸ Nat.le_trans haccGe0 (Nat.le_succ _),
                hacc1.symm ▸ Nat.succ_le_of_lt haLt, sW, _, cM, m0M, m1M, tm3, q0,
                q1, q2, hstkL, by simp [hsoaL], hm2, hsOk1, fun val hHom => ?_⟩
            dsimp only; rw [hacc1]; have hiS' := hiS val hHom; rw [ht2None, accFac_none] at hiS'
            exact acc_leaf hw haLt hsoaL (hmonEv val hHom) hiS'
          · frecipe bvp_gt_ (hJnotMul () ml rfl)
            frecipe bvp_gt (hJnotMul () ml rfl) har2B
            frecipe bvp_gt (hJnotMul () ml rfl) hopMulB
            obtain ⟨har2, hopMul⟩ := bvp_dec_ar_op .inline2 NodeOp.bvmul.toUInt16 harEq1 hopEq1
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopMulB
                  exact hopMulB)
            rcases hchSorts1.2 w ht1S har2 (Or.inr (Or.inr hopMul)) with ⟨h0N, h1N, h0S, h1S⟩
            fguard_ok hrFL => hspLt32; change sp1.toNat < 32 at hspLt32
            fsteps_straight; refine bvp_ld_a0 hmN1 rfl ?_
            rw [ha0Eq1]; fsteps_straight; refine bvp_ld_a1 hmN1 rfl ?_
            rw [ha1Eq1]
            fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat) h2sp0S hmStkL
              (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
            fsteps_straight
            refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) ((List.length_set ..).symm ▸ h2sp1S)
              hm1a (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1 hm1 => ?_
            c0_hfast_nobound
            let pk' := packTids nr1.a0.toBitVec nr1.a1.toBitVec
            let stk' := (sW.set (2 * sp1.toNat) pk').set (2 * sp1.toNat + 1) scBv
            change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
            have ha1Ne : nr1.a1.toNat ≠ noneId.toNat :=
              Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans h1N ht1Lt) hnnNone)
            obtain ⟨hokN, hevStk⟩ := acc_push1 (d := d) (sc1 := scBv) hspLt32 hstkL
              ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ (Or.inr ⟨Nat.lt_trans h1N ht1Lt, h1S⟩) hsOk1
            refine ih (aB, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
              ⟨hsp1_1.symm ▸ Nat.succ_le_of_lt hspLt32, haccGe0, haccLeCap, stk', aW, tm0, tm1,
                tm2, tm3, q0, q1, q2, by simp [stk', hstkL], hsoaL, acc_hm_fullmem hm1,
                by rw [hsp1_1]; exact hokN, fun val hHom => ?_⟩
            dsimp only; have hev := (hHom.2 t1.toNat ht1Lt nr1 hnr1 ht1S).2.2.2.1 har2 hopMul
            have heq := hiS val hHom; dsimp only at heq
            rw [ht2None, accFac_none, BitVec.mul_one, hev, ← BitVec.mul_assoc] at heq
            rw [hsp1_1]; dsimp only [stk', pk', scBv, t2] at heq hevStk ⊢
            rw [hevStk val]; simp only [UInt32.toNat_toBitVec, accFac_ne val ha1Ne, ← heq]
        · rw [← hkT2Ne]
          have ht2Ne : t2.toNat ≠ noneId.toNat := by
            have h := beq_eq_false_iff_ne.mp (by dsimp [Arg.val] at ht2NeB; exact ht2NeB)
            intro hEq; exact h (BitVec.eq_of_toNat_eq hEq)
          rcases ht2Ok with ht2Bad | ⟨ht2Lt, ht2S⟩
          · exact absurd ht2Bad ht2Ne
          fsteps_straight
          refine acc_wp_var_loop hAux32 t2 hnv16' hvmB' hvmP hcF (acc_hm_cl hmL) (fun _ => ?_)
          · obtain ⟨nr2, hnr2⟩ := bvp_nodeRec?_of_lt ht2Lt
            have hnb2 := nodeRec_bounds_of_rawDagCtx hctx ht2Lt hnr2; dsimp only at hnb2
            rcases hnb2 with ⟨_, _, _, _, ha0Eq2, ha1Eq2, _, hopEq2, harEq2, _, _, _, _, _, _, _,
              _⟩
            have hchSorts2 := bvp_ch_sorts hctx ht2Lt hnr2
            fsteps_straight; c0_hcall hAddr
            refine ⟨true, in0, cert, _, hdag, by rw [hnbE]; exact ht2Lt, hmBL, ?_⟩
            obtain ⟨Rnode2, hmN2⟩ := focus_rawNodeRec hdag (by rw [hnbE]; exact ht2Lt) hmBL
            let raw2 := rawNodeRec in0 cert t2.toNat
            change (bytes (rawNodeAddr iP cP in0 cert t2.toNat) raw2.toBytes ⋆ Rnode2) ml at hmN2
            dsimp only; fsteps_straight; refine bvp_ld_opar hmN2 (congrArg (_ + ·) rfl) ?_
            fsteps_straight; refine bvp_ld_opar hmN2 (congrArg (_ + ·) rfl) ?_
            fsteps_straight; c0_hstep_nobound
            refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
              (fun _ _ m' hm' => ?_) (fun JnotAdd2 hJnotAdd2 => ?_)
            · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; fsteps_straight
              refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
                (fun _ _ m' hm' => ?_) (fun JnotSub2 hJnotSub2 => ?_)
              · subst m'; (try dsimp only [Blocks.get]); c0_hstep_nobound; fsteps_straight
                refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
                  (fun _ _ m' hm' => ?_) (fun JnotNeg2 hJnotNeg2 => ?_)
                · subst m'; (try dsimp only [Blocks.get])
                  fguard_ok hrFL => haLt; change aB.toNat < cB.toNat at haLt
                  refine acc_wp_leaf2 hMonom hctx hstEq hw hvmP hvmO' ht1Lt ht1S ht2Lt ht2S
                    hstkMulFit houtFit hout2Fit hc30' haLt hstkL hsoaL hmL hrF
                    (fun c1 l0 l1 c2 r0 r1 m3 hm3 hm1V hm2V hm1Ev hm2Ev => ?_)
                  c0_hfast_nobound; have hacc1 : (aB + 1#64).toNat = aB.toNat + 1 :=
                    bvp_bv64_succ (Nat.lt_trans haLt hc30') (d_true rfl)
                  refine ih (aB + 1#64, sp1, bB - 1#64, ()) m3 hbud1
                    ⟨Nat.le_of_lt hsp1Lt32, hacc1.symm ▸ Nat.le_trans haccGe0 (Nat.le_succ _),
                      hacc1.symm ▸ Nat.succ_le_of_lt haLt, sW, _, c2, r0, r1, tm3,
                      c1, l0, l1, hstkL, by simp [hsoaL], hm3, hsOk1, fun val hHom => ?_⟩
                  dsimp only; rw [hacc1]; have hiS' := hiS val hHom
                  rw [accFac_ne val ht2Ne] at hiS'
                  exact acc_leaf2 hw haLt hsoaL hm1V hm2V (hm1Ev val hHom) (hm2Ev val hHom) hiS'
                · frecipe bvp_gt_ (hJnotNeg2 () ml rfl)
                  frecipe bvp_gt (hJnotNeg2 () ml rfl) har1B
                  frecipe bvp_gt (hJnotNeg2 () ml rfl) hopNegB
                  obtain ⟨har1, hopNeg⟩ := bvp_dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq2
                    hopEq2 (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B
                               exact har1B)
                    (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB
                        exact hopNegB)
                  rcases hchSorts2.1 w ht2S har1 hopNeg with ⟨h0N, h0S⟩
                  fguard_ok hrFL => hspLt32; change sp1.toNat < 32 at hspLt32
                  fsteps_straight; refine bvp_ld_a0 hmN2 rfl ?_
                  rw [ha0Eq2]
                  fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat) h2sp0S hmStkL
                    (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
                  fsteps_straight
                  refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) ((List.length_set ..).symm ▸ h2sp1S)
                    hm1a (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1 hm1 => ?_
                  c0_hfast_nobound
                  let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
                  let stk' := (sW.set (2 * sp1.toNat) (packTids t1 nr2.a0.toBitVec)).set
                    (2 * sp1.toNat + 1) scNeg
                  change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
                  have ha0Ne : nr2.a0.toNat ≠ noneId.toNat :=
                    Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans h0N ht2Lt) hnnNone)
                  obtain ⟨hokN, hevStk⟩ := acc_push1 (d := d) (sc1 := scNeg) hspLt32 hstkL
                    ⟨ht1Lt, ht1S⟩ (Or.inr ⟨Nat.lt_trans h0N ht2Lt, h0S⟩) hsOk1
                  refine ih (aB, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
                    ⟨hsp1_1.symm ▸ Nat.succ_le_of_lt hspLt32, haccGe0, haccLeCap, stk', aW, tm0,
                      tm1, tm2, tm3, q0, q1, q2, by simp [stk', hstkL], hsoaL, acc_hm_fullmem hm1,
                      by rw [hsp1_1]; exact hokN, fun val hHom => ?_⟩
                  dsimp only; have hev := ((hHom.2 t2.toNat ht2Lt nr2 hnr2 ht2S).1 har1 hopNeg)
                  have heq := hiS val hHom; dsimp only at heq
                  rw [accFac_ne val ht2Ne, hev, BitVec.mul_neg] at heq
                  rw [hsp1_1]; dsimp only [stk', scNeg, scBv, t1, pk] at heq hevStk ⊢
                  rw [hevStk val]; simp only [UInt32.toNat_toBitVec, accFac_ne val ha0Ne,
                    scNeg_mul hw, BitVec.neg_mul, BitVec.mul_neg, ← heq]
              · frecipe bvp_gt_ (hJnotSub2 () ml rfl)
                frecipe bvp_gt (hJnotSub2 () ml rfl) har2B
                frecipe bvp_gt (hJnotSub2 () ml rfl) hopSubB
                obtain ⟨har2, hSb⟩ := bvp_dec_ar_op .inline2 NodeOp.bvsub.toUInt16 harEq2 hopEq2
                  (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B
                      exact har2B)
                  (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopSubB
                      exact hopSubB)
                rcases hchSorts2.2 w ht2S har2 (Or.inr (Or.inl hSb)) with ⟨h0N, h1N, h0S, h1S⟩
                fguard_ok hrFL => hsp2B
                have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ hsp2B
                refine acc_wp_push2R true hsp2Le hstkL hdag (by rw [hnbE]; exact ht2Lt)
                  ha0Eq2 ha1Eq2 hmN2 hmL fun m1 hm1 => ?_
                c0_hfast_nobound; let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
                let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 nr2.a0.toBitVec)).set
                  (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2)
                  (packTids t1 nr2.a1.toBitVec)).set (2 * sp1.toNat + 3) scNeg
                have ha0Ne : nr2.a0.toNat ≠ noneId.toNat :=
                  Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans h0N ht2Lt) hnnNone)
                have ha1Ne : nr2.a1.toNat ≠ noneId.toNat :=
                  Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans h1N ht2Lt) hnnNone)
                obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scNeg) hsp2Le
                  hstkL ⟨ht1Lt, ht1S⟩ (Or.inr ⟨Nat.lt_trans h0N ht2Lt, h0S⟩) ⟨ht1Lt, ht1S⟩
                  (Or.inr ⟨Nat.lt_trans h1N ht2Lt, h1S⟩) hsOk1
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
            · frecipe bvp_gt_ (hJnotAdd2 () ml rfl)
              frecipe bvp_gt (hJnotAdd2 () ml rfl) har2B
              frecipe bvp_gt (hJnotAdd2 () ml rfl) hopAddB
              obtain ⟨har2, hopAdd⟩ := bvp_dec_ar_op .inline2 NodeOp.bvadd.toUInt16 harEq2 hopEq2
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B
                    exact har2B)
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopAddB
                    exact hopAddB)
              rcases hchSorts2.2 w ht2S har2 (Or.inl hopAdd) with ⟨h0N, h1N, h0S, h1S⟩
              fguard_ok hrFL => hsp2B
              have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ hsp2B
              refine acc_wp_push2R false hsp2Le hstkL hdag (by rw [hnbE]; exact ht2Lt)
                ha0Eq2 ha1Eq2 hmN2 hmL fun m1 hm1 => ?_
              c0_hfast_nobound
              let stk' := (((sW.set (2 * sp1.toNat) (packTids t1 nr2.a0.toBitVec)).set
                (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2)
                (packTids t1 nr2.a1.toBitVec)).set (2 * sp1.toNat + 3) scBv
              have ha0Ne : nr2.a0.toNat ≠ noneId.toNat :=
                Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans h0N ht2Lt) hnnNone)
              have ha1Ne : nr2.a1.toNat ≠ noneId.toNat :=
                Nat.ne_of_lt (Nat.lt_trans (Nat.lt_trans h1N ht2Lt) hnnNone)
              obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scBv) hsp2Le
                hstkL ⟨ht1Lt, ht1S⟩ (Or.inr ⟨Nat.lt_trans h0N ht2Lt, h0S⟩) ⟨ht1Lt, ht1S⟩
                (Or.inr ⟨Nat.lt_trans h1N ht2Lt, h1S⟩) hsOk1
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
      · frecipe bvp_gt_ (hJnotNeg () ml rfl)
        frecipe bvp_gt (hJnotNeg () ml rfl) har1B
        frecipe bvp_gt (hJnotNeg () ml rfl) hopNegB
        obtain ⟨har1, hopNeg⟩ := bvp_dec_ar_op .inline1 NodeOp.bvneg.toUInt16 harEq1 hopEq1
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har1B; exact har1B)
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopNegB; exact hopNegB)
        rcases hchSorts1.1 w ht1S har1 hopNeg with ⟨h0N, h0S⟩
        fguard_ok hrFL => hspLt32; change sp1.toNat < 32 at hspLt32
        fsteps_straight; refine bvp_ld_a0 hmN1 rfl ?_
        rw [ha0Eq1]; fsteps_straight; refine bvp_wp_st64 sp0 (2 * sp1.toNat) h2sp0S hmStkL
          (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh0) fun m1a hm1a => ?_
        fsteps_straight
        refine bvp_wp_st64 sp0 (2 * sp1.toNat + 1) ((List.length_set ..).symm ▸ h2sp1S) hm1a
          (by dsimp only [Arg.val]; exact congrArg (sp0 + ·) hsh1) fun m1 hm1 => ?_
        c0_hfast_nobound
        let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
        let stk' := (sW.set (2 * sp1.toNat) (packTids nr1.a0.toBitVec t2)).set
          (2 * sp1.toNat + 1) scNeg
        change (array (t := i64) sp0 stk' ⋆ _) m1 at hm1
        obtain ⟨hokN, hevStk⟩ := acc_push1 (d := d) (sc1 := scNeg) hspLt32 hstkL
          ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ ht2Ok hsOk1
        refine ih (aB, sp1 + 1#64, bB - 1#64, ()) m1 hbud1
          ⟨hsp1_1.symm ▸ Nat.succ_le_of_lt hspLt32, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2,
            tm3, q0, q1, q2, by simp [stk', hstkL], hsoaL, acc_hm_fullmem hm1,
            by rw [hsp1_1]; exact hokN, fun val hHom => ?_⟩
        dsimp only; have hev := ((hHom.2 t1.toNat ht1Lt nr1 hnr1 ht1S).1 har1 hopNeg)
        have heq := hiS val hHom; dsimp only at heq; rw [hev] at heq
        rw [hsp1_1]; dsimp only [stk', scNeg, scBv, t2, pk] at heq hevStk ⊢
        rw [hevStk val]; simp only [UInt32.toNat_toBitVec, scNeg_mul hw, ← heq]
    · frecipe bvp_gt_ (hJnotSub () ml rfl)
      frecipe bvp_gt (hJnotSub () ml rfl) har2B
      frecipe bvp_gt (hJnotSub () ml rfl) hopSubB
      obtain ⟨har2, hSb⟩ := bvp_dec_ar_op .inline2 NodeOp.bvsub.toUInt16 harEq1 hopEq1
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopSubB; exact hopSubB)
      rcases hchSorts1.2 w ht1S har2 (Or.inr (Or.inl hSb)) with ⟨h0N, h1N, h0S, h1S⟩
      fguard_ok hrFL => hsp2B
      have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ hsp2B
      refine acc_wp_push2L true hsp2Le hstkL hdag (by rw [hnbE]; exact ht1Lt)
        ha0Eq1 ha1Eq1 hmN1 hmL fun m1 hm1 => ?_
      c0_hfast_nobound; let scNeg := scBv * 0xFFFFFFFFFFFFFFFF#64
      let stk' := (((sW.set (2 * sp1.toNat) (packTids nr1.a0.toBitVec t2)).set
        (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2) (packTids nr1.a1.toBitVec t2)).set
        (2 * sp1.toNat + 3) scNeg
      obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scNeg) hsp2Le hstkL
        ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ ht2Ok ⟨Nat.lt_trans h1N ht1Lt, h1S⟩ ht2Ok hsOk1
      refine ih (aB, sp1 + 2#64, bB - 1#64, ()) m1 hbud1
        ⟨hsp2Nat ▸ hsp2Le, haccGe0, haccLeCap, stk', aW, tm0, tm1, tm2, tm3, q0, q1, q2,
          by simp [stk', hstkL], hsoaL, hm1, by rw [hsp2Nat]; exact hokN, fun val hHom => ?_⟩
      dsimp only; have hev := (hHom.2 t1.toNat ht1Lt nr1 hnr1 ht1S).2.2.1 har2 hSb
      have heq := hiS val hHom; dsimp only at heq ⊢
      rw [hev, BitVec.sub_eq_add_neg, BitVec.mul_add, BitVec.add_mul] at heq
      rw [hsp2Nat]; dsimp only [stk', scNeg, scBv, t2, pk] at heq hevStk ⊢
      rw [hevStk val]
      simp only [UInt32.toNat_toBitVec, scNeg_mul hw, BitVec.neg_mul, BitVec.mul_neg, ← heq]
  · frecipe bvp_gt_ (hJnotAdd () ml rfl)
    frecipe bvp_gt (hJnotAdd () ml rfl) har2B
    frecipe bvp_gt (hJnotAdd () ml rfl) hopAddB
    obtain ⟨har2, hopAdd⟩ := bvp_dec_ar_op .inline2 NodeOp.bvadd.toUInt16 harEq1 hopEq1
      (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at har2B; exact har2B)
      (by dsimp [Arg.val, liftCmp, CmpOp.evalBool, CmpOp.evalBits] at hopAddB; exact hopAddB)
    rcases hchSorts1.2 w ht1S har2 (Or.inl hopAdd) with ⟨h0N, h1N, h0S, h1S⟩
    fguard_ok hrFL => hsp2B
    have hsp2Le : sp1.toNat + 2 ≤ 32 := hsp2Nat ▸ hsp2B
    refine acc_wp_push2L false hsp2Le hstkL hdag (by rw [hnbE]; exact ht1Lt)
      ha0Eq1 ha1Eq1 hmN1 hmL fun m1 hm1 => ?_
    c0_hfast_nobound
    let stk' := (((sW.set (2 * sp1.toNat) (packTids nr1.a0.toBitVec t2)).set
      (2 * sp1.toNat + 1) scBv).set (2 * sp1.toNat + 2) (packTids nr1.a1.toBitVec t2)).set
      (2 * sp1.toNat + 3) scBv
    obtain ⟨hokN, hevStk⟩ := acc_push2 (d := d) (sc0 := scBv) (sc1 := scBv) hsp2Le hstkL
      ⟨Nat.lt_trans h0N ht1Lt, h0S⟩ ht2Ok ⟨Nat.lt_trans h1N ht1Lt, h1S⟩ ht2Ok hsOk1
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
