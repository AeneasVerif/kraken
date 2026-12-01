/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
meta import Lean.Elab.Tactic

/-!
# Shared Pure Helper Lemmas for `Proofs.Internal` (`Proofs.Internal.Basic`)

Pure sizing, alignment, `BitVec`, and `List` helper lemmas shared across the per-function
WP proofs under `Proofs/Internal/*.lean` (`0` `Src.*` imports, `0` `Proof.*` imports, no
`public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Sizing & Alignment Bounds -/

public theorem fullMinDepthOf_le (mx : Nat) : fullMinDepthOf mx ≤ 1000 := by
  unfold fullMinDepthOf; split <;> omega

public theorem fullFixedBytes_lt {mx : Nat} (hmx : mx < 2 * dimacsBound) :
    fullFixedBytes mx < 2 ^ 38 := by
  unfold fullFixedBytes valsBytes markBytes u32FullBytes fullMinDepthOf dimacsBound at *
  split <;> omega

public theorem fullInitAp_add_rp_le (adyn : Nat) :
    fullInitAp adyn + fullInitRp adyn ≤ adyn / 8 := by
  have h1 : fullInitAp adyn ≤ (adyn / 8 * 3) / 5 := Nat.min_le_left _ _
  unfold fullInitRp; omega

/-! ## 2. BitVec Arithmetic & Alignment -/

public theorem bv64_align8_add7 {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (((x.toNat + 7) / 8) * 8) := by
  apply BitVec.eq_of_toNat_eq
  have hadd : (x + 7#64).toNat = x.toNat + 7 := by
    simp only [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl]; omega
  have hnot : (~~~7#64 : BitVec 64).toNat = 2 ^ 64 - 8 := by decide
  have hdiv := Nat.and_div_two_pow (a := x.toNat + 7) (b := 2 ^ 64 - 8) (n := 3)
  have hrem := Nat.and_mod_two_pow (a := x.toNat + 7) (b := 2 ^ 64 - 8) (n := 3)
  have hbdiv : (2 ^ 64 - 8) / 2 ^ 3 = 2 ^ 61 - 1 := by decide
  have hbrem : (2 ^ 64 - 8) % 2 ^ 3 = 0 := by decide
  rw [hbdiv] at hdiv; rw [hbrem, Nat.and_zero] at hrem
  have hlt : (x.toNat + 7) / 8 < 2 ^ 61 := by omega
  have hq : ((x.toNat + 7) / 8) &&& (2 ^ 61 - 1) = (x.toNat + 7) / 8 := by
    simpa [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt] using
      Nat.and_two_pow_sub_one_eq_mod ((x.toNat + 7) / 8) 61
  have hpow : (2 ^ 3 : Nat) = 8 := by decide
  rw [hpow] at hdiv hrem; rw [hq] at hdiv
  rw [BitVec.toNat_and, hadd, hnot, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : ((x.toNat + 7) / 8) * 8 < 2 ^ 64)]
  omega

public theorem bv64_align8_ofNat {n : Nat} (hn : n + 7 < 2 ^ 64) :
    (BitVec.ofNat 64 n + 7#64) &&& ~~~7#64 = BitVec.ofNat 64 (((n + 7) / 8) * 8) := by
  have h1 := bv64_align8_add7 (x := BitVec.ofNat 64 n)
    (by simp only [BitVec.toNat_ofNat]; omega)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at h1

public theorem bv64_shl_eq (k : Nat) {x : BitVec 64} (hx : 2 ^ k * x.toNat < 2 ^ 64) :
    x <<< k = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hx]

public theorem bv64_ushr_eq (k : Nat) (x : BitVec 64) :
    x >>> k = BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

public theorem bv64_and_not1_le (x : BitVec 64) :
    (x &&& ~~~(1 : BitVec 64)).toNat ≤ x.toNat := by
  simp only [BitVec.toNat_and, BitVec.toNat_not, show (1 : BitVec 64).toNat = 1 from rfl]
  exact Nat.and_le_left

public theorem bv64_min_cap_gt {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (hlt : (BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 n).toNat) :
    BitVec.ofNat 64 c = BitVec.ofNat 64 (min n c) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at hlt
  rw [Nat.min_eq_right (Nat.le_of_lt hlt)]

public theorem bv64_min_cap_le {c n : Nat} (hc : c < 2 ^ 64) (hn : n < 2 ^ 64)
    (hle : ¬ (BitVec.ofNat 64 c).toNat < (BitVec.ofNat 64 n).toNat) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 (min n c) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn] at hle
  rw [Nat.min_eq_left (Nat.not_lt.mp hle)]

/-! ## 3. List Fill & Equality Helpers -/

public theorem list_eq_replicate_of_forall {α : Type} {xs : List α} {n : Nat} {x : α}
    (hlen : xs.length = n) (h : ∀ j < n, xs[j]? = some x) : xs = List.replicate n x := by
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
  have hg := h j (by simpa using hj2)
  rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hg; simpa using hg

public theorem list_eq_map_range_of_forall {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (h : ∀ j < n, xs[j]? = some (BitVec.ofNat 32 j)) :
    xs = (List.range n).map (BitVec.ofNat 32) := by
  refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
  have hj : j < n := by simpa using hj2
  have hg := h j hj
  rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hg; simpa [hj] using hg

public theorem wvec_eq_replicate_of_pairs {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = 2 * n)
    (h : ∀ j < n, xs[2 * j]? = some 0#32 ∧ xs[2 * j + 1]? = some 0#32) :
    xs = List.replicate (2 * n) 0#32 := by
  refine list_eq_replicate_of_forall hlen fun i hi => ?_
  have hq := h (i / 2) (by omega); have hdm := Nat.div_add_mod i 2
  rcases Nat.mod_two_eq_zero_or_one i with hm0 | hm1
  · rw [hm0, Nat.add_zero] at hdm; simpa [hdm] using hq.1
  · rw [hm1] at hdm; simpa [hdm] using hq.2

/-! ## 4. `FullHdr` 140-Word Tail Helpers & `rw_pk_sets` -/

/-- Rewrite every `pk = xs.set ...` hypothesis (newest first) into the goal. -/
scoped elab "rw_pk_sets" : tactic => Lean.Elab.Tactic.withMainContext do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let lctx ← g.withContext Lean.getLCtx
  for decl? in lctx.decls.toList.reverse do
    if let some ldecl := decl? then
      if !ldecl.isImplementationDetail && ldecl.type.isAppOfArity ``Eq 3 then
        if (ldecl.type.getArg! 2).isAppOf ``List.set then
          let target ← g.getType
          try
            let rr ← g.rewrite target ldecl.toExpr
            g ← g.replaceTargetEq rr.eNew rr.eqProof
          catch _ => pure ()
  Lean.Elab.Tactic.replaceMainGoal [g]

private theorem bytesOf_i64_inj :
    ∀ (xs ys : List (BitVec 64)), xs.length = ys.length →
      bytesOf (t := i64) xs = bytesOf (t := i64) ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, h => by
    have h1 := Int.toBytes_length 8 ((toBits i64 x).setWidth 64).toInt
    have h2 := Int.toBytes_length 8 ((toBits i64 y).setWidth 64).toInt
    obtain ⟨hb, hr⟩ := List.append_inj (h : Int.toBytes 8 _ ++ _ = Int.toBytes 8 _ ++ _)
      (h1.trans h2.symm)
    have hxy : x = y := by
      have hi := congrArg (fun bs => BitVec.ofInt 64 (Int.ofBytes bs)) hb
      simpa only [toBits, i64, Ty.bytes, Ty.size, show (8 * 8 : Nat) = 64 from rfl,
        BitVec.setWidth_eq, BitVec.ofInt_ofBytes_toBytes 64 8 rfl] using hi
    rw [hxy, bytesOf_i64_inj xs ys (Nat.succ.inj hlen) hr]

@[expose] public def hdrChunkA (h : FullHdr) : List (BitVec 64) :=
  [ h.arena_cap, h.wcap, h.arena_len, h.wlen, h.values, h.mark, h.level, h.reason, h.trail,
    h.watch_vec, h.arena, h.watch_stk, h.delayed, h.tmp_lits, h.trail_end, h.propagated,
    h.cur_level, h.fuel, h.confl_ref, h.tmp_cnt, h.tmp_len, h.heap, h.pos, h.score, h.phases,
    h.min_stk, h.min_clr, h.heap_len, h.scinc, h.min_depth, h.min_clr_len, h.min_clr_full,
    h.rel_period, h.rel_limit, h.rel_wait ]

@[expose] public def hdrChunkB (h : FullHdr) : List (BitVec 64) :=
  [ h.rel_u, h.rel_v, h.rel_trigger, h.conflicts, h.learned_lits, h.min_removed, h.trail_pos,
    h.q_prev, h.q_next, h.q_stamp, h.phases_target, h.phases_best, h.wsort, h.shrink_stk,
    h.red_refs, h.glue_used, h.red_cap, h.delayed_cap, h.delayed_len, h.wusable, h.arena_garbage,
    h.first_reducible, h.num_irred, h.num_redundant, h.num_binary, h.unflushed, h.probing,
    h.confl_type, h.confl_lit0, h.confl_lit1, h.stable, h.switched, h.mode_count,
    h.mode_confl_lim, h.mode_tick_lim ]

@[expose] public def hdrChunkC (h : FullHdr) : List (BitVec 64) :=
  [ h.mode_saved_ticks, h.search_ticks, h.q_first, h.q_last, h.q_search_idx, h.q_search_stamp,
    h.q_cur_stamp, h.target_assigned, h.best_assigned, h.rephase_limit, h.rephased,
    h.reduce_limit, h.reductions, h.tier1, h.tier2, h.restarts, h.restart_limit,
    h.ema_fast_biased, h.ema_fast_exp, h.ema_slow_biased, h.ema_slow_exp, h.oom, h.max_vars,
    h.cur_vars, h.bva_cap, h.unassigned, h.flags, h.lit_mark, h.repr, h.sim_sig, h.frame_trail,
    h.frame_dec, h.work_stk1, h.work_stk2, h.tarjan_mark ]

@[expose] public def hdrChunkD (h : FullHdr) : List (BitVec 64) :=
  [ h.tarjan_reach, h.walk_vals, h.walk_best, h.extend_stk, h.extend_cap, h.extend_len,
    h.scratch_buf, h.scratch_cap, h.last_learned, h.rng_state, h.chrono_levels, h.otfs_cnt,
    h.eager_sub_cnt, h.probe_limit, h.probings, h.elim_limit, h.eliminations, h.elim_bound,
    h.dense_mode, h.inconsistent, h.iterating, h.hbr_cnt, h.trans_cnt, h.viv_cnt, h.subst_cnt,
    h.cong_cnt, h.sweep_cnt, h.bve_cnt, h.bce_cnt, h.bva_cnt, h.walk_cnt_stat, h.fwd_sub_cnt,
    h.fwd_str_cnt, h.ant_sz, h.res_sz ]

@[expose] public def hdrWords140 (h : FullHdr) : List (BitVec 64) :=
  hdrChunkA h ++ (hdrChunkB h ++ (hdrChunkC h ++ hdrChunkD h))

public theorem hdrWords140_len (h : FullHdr) : (hdrWords140 h).length = 140 := by
  simp only [hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC, hdrChunkD, List.length_append,
    List.length_cons, List.length_nil]

private theorem hdrChunkA_len (h : FullHdr) : (hdrChunkA h).length = 35 := rfl
private theorem hdrChunkB_len (h : FullHdr) : (hdrChunkB h).length = 35 := rfl
private theorem hdrChunkC_len (h : FullHdr) : (hdrChunkC h).length = 35 := rfl

public theorem hdrWords140_lt35 (h : FullHdr) {i : Nat} (hi : i < 35) :
    (hdrWords140 h)[i]? = (hdrChunkA h)[i]? := by
  rw [hdrWords140, List.getElem?_append_left (by rw [hdrChunkA_len]; exact hi)]

public theorem hdrWords140_lt70 (h : FullHdr) {i : Nat} (h1 : 35 ≤ i) (h2 : i < 70) :
    (hdrWords140 h)[i]? = (hdrChunkB h)[i - 35]? := by
  rw [hdrWords140, List.getElem?_append_right (by rw [hdrChunkA_len]; exact h1),
    hdrChunkA_len, List.getElem?_append_left (by rw [hdrChunkB_len]; omega)]

public theorem hdrWords140_lt105 (h : FullHdr) {i : Nat} (h1 : 70 ≤ i) (h2 : i < 105) :
    (hdrWords140 h)[i]? = (hdrChunkC h)[i - 70]? := by
  rw [hdrWords140, List.getElem?_append_right (by rw [hdrChunkA_len]; omega), hdrChunkA_len,
    List.getElem?_append_right (by rw [hdrChunkB_len]; omega), hdrChunkB_len,
    List.getElem?_append_left (by rw [hdrChunkC_len]; omega), Nat.sub_sub]

public theorem hdrWords140_ge105 (h : FullHdr) {i : Nat} (h1 : 105 ≤ i) :
    (hdrWords140 h)[i]? = (hdrChunkD h)[i - 105]? := by
  rw [hdrWords140, List.getElem?_append_right (by rw [hdrChunkA_len]; omega), hdrChunkA_len,
    List.getElem?_append_right (by rw [hdrChunkB_len]; omega), hdrChunkB_len,
    List.getElem?_append_right (by rw [hdrChunkC_len]; omega), hdrChunkC_len,
    Nat.sub_sub, Nat.sub_sub]

public theorem fullHdr_toBytes_hdrWords140 (h : FullHdr) :
    FullHdr.toBytes h = h.d.toBytes ++ bytesOf (t := i64) (hdrWords140 h) := by
  unfold FullHdr.toBytes KissatDimacs.toBytes hdrWords140 hdrChunkA hdrChunkB hdrChunkC hdrChunkD
    bytesOf toBits Ty.bytes Ty.size i64
  simp only [List.append_assoc]; rfl

public theorem hdrAt_eq_dimacs_array64 (hp : BitVec 64) (h : FullHdr) :
    Eq (h.At hp) = (Eq (h.d.At hp) ⋆ array64 (hp + 32) (hdrWords140 h)) := by
  have hfit : 8 * (hdrWords140 h).length ≤ 2 ^ 64 := by rw [hdrWords140_len]; decide
  have hlen_d := KissatDimacs.toBytes_length h.d
  have hsplit := FC.bytes_prefix hp (FullHdr.toBytes h) 32
    (by rw [FullHdr.toBytes_length]; decide) (by rw [FullHdr.toBytes_length]; decide)
  rw [fullHdr_toBytes_hdrWords140, List.take_left' hlen_d, List.drop_left' hlen_d,
    show (BitVec.ofNat 64 32 : BitVec 64) = 32 from rfl] at hsplit
  rw [show Eq (h.At hp) = bytes hp (FullHdr.toBytes h) from rfl, fullHdr_toBytes_hdrWords140,
    hsplit, show bytes hp h.d.toBytes = Eq (h.d.At hp) from rfl, array64_eq_array]
  congr 1; funext m; apply propext; constructor
  · intro hm; have hb := array_bytes (t := i64) (hp + 32) (hdrWords140 h) hfit
    change (bytesOf (t := i64) (hdrWords140 h)).At (hp + 32) = m at hm; rwa [hm] at hb
  · intro hm; exact (array_eq_bytesOf (t := i64) (hp + 32) _ hfit hm).symm

@[expose] public noncomputable def hdrOfDimacsTail (d : KissatDimacs)
    (ws : List (BitVec 64)) : FullHdr :=
  FullHdr.fromBytes (d.toBytes ++ bytesOf (t := i64) ws)

public theorem hdrOfDimacsTail_d {d : KissatDimacs} {ws : List (BitVec 64)}
    (hws : ws.length = 140) :
    (hdrOfDimacsTail d ws).d = d ∧ hdrWords140 (hdrOfDimacsTail d ws) = ws := by
  have hlen : (d.toBytes ++ bytesOf (t := i64) ws).length = FullHdr.sizeof := by
    simp only [List.length_append, KissatDimacs.toBytes_length, bytesOf_length, Ty.bytes,
      Ty.size, i64, hws]; decide
  have hto := FullHdr.toBytes_fromBytes _ hlen; rw [fullHdr_toBytes_hdrWords140] at hto
  obtain ⟨hd, htl⟩ := List.append_inj hto
    ((KissatDimacs.toBytes_length _).trans (KissatDimacs.toBytes_length d).symm)
  exact ⟨KissatDimacs.toBytes_inj hd,
    bytesOf_i64_inj _ _ ((hdrWords140_len _).trans hws.symm) htl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal