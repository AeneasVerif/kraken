/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.WalkRunHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_walk_run` (`Proofs.Walk.kissat_walk_run`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.PropSearch LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `WalkRunLoopMem` Micro-Kit -/

private theorem wr_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem wr_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem wr_sub64 {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem wr_add1_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  wr_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem wr_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := wr_sub64 (b := 1#64) h
private theorem wr_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem wr_shr_toNat (x : BitVec 64) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem wr_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem wr_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem wr_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (1 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])
private theorem wr_ne_zero_pos {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem wr_pos_ne_zero {x : BitVec 64} (h : 0 < x.toNat) : x ≠ 0#64 :=
  fun hz => Nat.ne_of_gt h (congrArg BitVec.toNat hz)
private theorem wr_4mv_lt64 {mv : Nat} (h : mv < 2 * dimacsBound) : 4 * mv < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem wr_2mv_lt64 {mv : Nat} (h : mv < 2 * dimacsBound) : 2 * mv < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right mv (by decide : 2 ≤ 4)) (wr_4mv_lt64 h)

private theorem wr_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 h) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem wr_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := wr_ld_l h fun a => wr_ld_l a fun a => wr_ld_l a hl
private theorem wr_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  Exists.elim (sep_extract_eq2 h) fun _ hex =>
    have hr := hs hex.1; ⟨storeOk_frame hex.2 hr.1, sep_eq_subst hr.2 (storeMem_frame hex.2 hr.1 v)⟩
private theorem wr_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  wr_st_l h fun a => wr_st_l a fun a => wr_st_l a hs
private theorem wr_ld_r_gen {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  wr_ld_l (sep_comm P Q ▸ h) hl
private theorem wr_st_r_gen {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  have hr := wr_st_l (sep_comm P Q ▸ h) hs
  ⟨hr.1, sep_comm Q' P ▸ hr.2⟩
private theorem wr_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem wr_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have hr := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hr.1, sep_comm (array a (xs.set i v)) P ▸ hr.2⟩
private theorem wr_hdr_ld_base {h0 : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem wr_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m) :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

/-! ## 1. Post-Collect & Loop Invariant Predicates (Zero `private structure` / `abbrev`) -/

private def WalkRunPostCol (F_cur : List (List Nat)) (h0 hC : FullHdr)
    (vs0 vsC : ArrVals) : Prop :=
  (hC = (((((h0.set_wlen hC.wlen).set_wusable hC.wusable).set_num_binary hC.num_binary).set_oom
    hC.oom).set_arena_garbage hC.arena_garbage).set_num_irred hC.num_irred) ∧
  (∀ a, a ∉ walkRunArrs → vsC a = vs0 a) ∧
  (vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.phases_target = vs0.phases_target ∧
    vsC.reason = vs0.reason ∧ vsC.trail = vs0.trail ∧ vsC.trail_pos = vs0.trail_pos ∧
    vsC.glue_used = vs0.glue_used) ∧
  WatchesInv F_cur hC.cur_vars.toNat hC.arena_len.toNat hC.wlen.toNat
    vsC.arena vsC.watch_vec vsC.watch_stk ∧
  (∀ l < 2 * hC.cur_vars.toNat,
    Spec.Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
      (watchSize vsC.watch_vec l) = []) ∧
  LitMarksClear hC.max_vars.toNat vsC.lit_mark ∧
  ArenaRefsGarbPerm h0.arena_len.toNat vs0.arena vsC.arena ∧
  ArenaVarsNodup hC.arena_len.toNat vsC.arena ∧
  arenaLargeSrchOk (arenaClauseRefs vsC.arena hC.arena_len.toNat) vsC.arena ∧
  ArenaClausesInv F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena

private def WalkTlInv (F_cur : List (List Nat)) (h0 hW hX1 : FullHdr)
    (vs0 vs4 : ArrVals) (limit hp : BitVec 64) (R : Mem 64 → Prop)
    (tl bp : BitVec 64) (tok : Bool) (m : Mem 64) : Prop :=
  tl.toNat ≤ limit.toNat ∧ (tok = true → bp.toNat ≤ tl.toNat) ∧
  ∃ vs, (∀ a, a ∉ walkRunLoopArrs → vs a = vs4 a) ∧
    WalkRunInv F_cur h0 hW hX1 vs0 vs4 vs ∧ WalkRunLoopMem hX1 hp vs4 vs R m

private def WalkKInv (F_cur : List (List Nat)) (h0 hW hX1 : FullHdr)
    (vs0 vs4 : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop) (bound : Nat)
    (k : BitVec 64) (m : Mem 64) : Prop :=
  k.toNat ≤ bound ∧ ∃ vs, (∀ a, a ∉ walkRunLoopArrs → vs a = vs4 a) ∧
    WalkRunInv F_cur h0 hW hX1 vs0 vs4 vs ∧ WalkRunLoopMem hX1 hp vs4 vs R m

private def WalkLoopInv (F_cur : List (List Nat)) (h0 hC : FullHdr) (vs0 vs4 : ArrVals)
    (limit hp : BitVec 64) (R1 : Mem 64 → Prop)
    (st : FullHdr × Tup Val [i64, i64, i64, i64, .bool, i64, i64]) (m : Mem 64) : Prop :=
  st.2.2.1.toNat ≤ limit.toNat ∧
  (st.2.2.2.2.2.1 = true → st.2.2.2.1.toNat ≤ st.2.2.1.toNat) ∧
  ∃ vsX, (∀ a, a ∉ walkRunLoopArrs → vsX a = vs4 a) ∧
    WalkRunInv F_cur h0 hC st.1 vs0 vs4 vsX ∧ WalkRunLoopMem st.1 hp vs4 vsX R1 m

private def WalkBrkPost (F_cur : List (List Nat)) (h0 hC : FullHdr) (vs0 vs4 : ArrVals)
    (hp : BitVec 64) (R1 : Mem 64 → Prop)
    (_xs : Tup Val [i64, i64, i64, i64, .bool, i64, i64]) (m : Mem 64) : Prop :=
  ∃ hX vsX, (∀ a, a ∉ walkRunLoopArrs → vsX a = vs4 a) ∧
    WalkRunInv F_cur h0 hC hX vs0 vs4 vsX ∧ WalkRunLoopMem hX hp vs4 vsX R1 m

private theorem walk_run_post_col_mk {F_cur : List (List Nat)} {h0 : FullHdr}
    {wlen1 wu1 nb1 oom1 ag2 ni2 : BitVec 64} {vs0 vsR1 vs1 vs2 : ArrVals}
    (hunR1 : ∀ a, a ∉ walkEnterDenseArrs → vsR1 a = vs0 a)
    (hvaR1 : vsR1.values = vs0.values) (hlvR1 : vsR1.level = vs0.level)
    (hlmR1 : LitMarksClear (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).max_vars.toNat vsR1.lit_mark)
    (hun1 : ∀ a, a ∉ [.walk_vals, .walk_best, .tarjan_reach] → vs1 a = vsR1 a)
    (hun2 : ∀ a, a ∉ [.arena, .scratch_buf] → vs2 a = vs1 a)
    (hpm2 : ArenaRefsGarbPerm (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).arena_len.toNat
      vs1.arena vs2.arena)
    (har2 : ArenaClausesInv F_cur
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage ag2).set_num_irred
        ni2).cur_vars.toNat
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage ag2).set_num_irred
        ni2).arena_len.toNat
      vs2.arena)
    (hwat2 : WatchesInv F_cur
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage ag2).set_num_irred
        ni2).cur_vars.toNat
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage ag2).set_num_irred
        ni2).arena_len.toNat
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage ag2).set_num_irred
        ni2).wlen.toNat
      vs2.arena vs2.watch_vec vs2.watch_stk)
    (hnd2 : ArenaVarsNodup
      (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage ag2).set_num_irred
        ni2).arena_len.toNat
      vs2.arena)
    (hsrch2 : arenaLargeSrchOk
      (arenaClauseRefs vs2.arena
        (((walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).set_arena_garbage ag2).set_num_irred
          ni2).arena_len.toNat)
      vs2.arena)
    (hnilR1 : ∀ l < 2 * (walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1).cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vsR1.watch_stk (watchOff vsR1.watch_vec l)
        (watchSize vsR1.watch_vec l) = []) :
    let hR1 := walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1
    WalkRunPostCol F_cur h0 ((hR1.set_arena_garbage ag2).set_num_irred ni2) vs0 vs2 := by
  have hun02 : ∀ a, a ∉ walkRunArrs → vs2 a = vs0 a :=
    walk_unowned_trans (walk_unowned_mono walkEnterDenseArrs_sub_walkRun hunR1)
      (walk_unowned_trans (fun a ha => hun1 a fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ha (by decide)
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact ha (by decide)
          · rcases List.mem_singleton.mp hm with rfl; exact ha (by decide))
        (fun a ha => hun2 a fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ha (by decide)
          · rcases List.mem_singleton.mp hm with rfl; exact ha (by decide)))
  have hkeep : ∀ a, a ∉ [.arena, .scratch_buf, .walk_vals, .walk_best, .tarjan_reach] →
      vs2 a = vsR1 a := fun a ha =>
    (hun2 a fun h => ha (by
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · rcases List.mem_singleton.mp h with rfl; decide)).trans
    (hun1 a fun h => ha (by
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · rcases List.mem_cons.mp h with rfl | h
        · decide
        · rcases List.mem_singleton.mp h with rfl; decide))
  have hwv2 : vs2.watch_vec = vsR1.watch_vec := hkeep .watch_vec (by decide)
  have hws2 : vs2.watch_stk = vsR1.watch_stk := hkeep .watch_stk (by decide)
  have har10 : vs1.arena = vs0.arena :=
    (hun1 .arena (by decide)).trans (hunR1 .arena (by decide))
  refine ⟨rfl, hun02,
    ⟨(hkeep .values (by decide)).trans hvaR1, (hkeep .level (by decide)).trans hlvR1,
     (hkeep .phases_target (by decide)).trans (hunR1 .phases_target (by decide)),
     (hkeep .reason (by decide)).trans (hunR1 .reason (by decide)),
     (hkeep .trail (by decide)).trans (hunR1 .trail (by decide)),
     (hkeep .trail_pos (by decide)).trans (hunR1 .trail_pos (by decide)),
     (hkeep .glue_used (by decide)).trans (hunR1 .glue_used (by decide))⟩,
    hwat2, ?_, ?_, ?_, hnd2, hsrch2, har2⟩
  · rw [hwv2, hws2]; exact hnilR1
  · rw [show vs2.lit_mark = vsR1.lit_mark from hkeep .lit_mark (by decide)]; exact hlmR1
  · rw [← har10]; exact hpm2

private theorem walk_run_keep4_trans {vsC vs3 vs4 : ArrVals}
    (h3 : ∀ a, a ∉ [.scratch_buf] → vs3 a = vsC a)
    (h4 : ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs4 a = vs3 a) :
    ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs4 a = vsC a := fun a ha =>
  (h4 a ha).trans (h3 a fun h => ha (by rcases List.mem_singleton.mp h with rfl; decide))

private theorem walk_run_init_inv_from_conn {F_cur : List (List Nat)}
    {h0 hC : FullHdr} {vs0 vsC vs4 : ArrVals}
    (hbC : WalkHdrBounds hC) (hpc : WalkRunPostCol F_cur h0 hC vs0 vsC)
    (hlen4 : ArrLensOk hC walkRunArrs vs4) (hexps4 : WalkTblExpsOk vs4.scratch_buf)
    (hkeep4 : ∀ a, a ∉ [.wsort, .tarjan_mark, .tarjan_reach, .scratch_buf] → vs4 a = vsC a) :
    WalkRunInv F_cur h0 hC hC vs0 vs4 vs4 := by
  rcases hpc with ⟨hC_eq, hun0, ⟨hva, hlv, hpt, hre, htr, htp, hgl⟩, hmw, hnil, hlm, hpm, hnd,
    hsrch, har⟩
  have har4 : vs4.arena = vsC.arena := hkeep4 .arena (by decide)
  have hwv4 : vs4.watch_vec = vsC.watch_vec := hkeep4 .watch_vec (by decide)
  have hws4 : vs4.watch_stk = vsC.watch_stk := hkeep4 .watch_stk (by decide)
  have hlm4 : vs4.lit_mark = vsC.lit_mark := hkeep4 .lit_mark (by decide)
  have hun40 : ∀ a, a ∉ walkRunArrs → vs4 a = vs0 a := fun a ha =>
    (hkeep4 a fun h => ha (by
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · rcases List.mem_cons.mp h with rfl | h
        · decide
        · rcases List.mem_cons.mp h with rfl | h
          · decide
          · rcases List.mem_singleton.mp h with rfl; decide)).trans (hun0 a ha)
  exact walkRunInv_of_init (vsW := vs4) hbC hun40
    ((hkeep4 .values (by decide)).trans hva) ((hkeep4 .level (by decide)).trans hlv)
    ((hkeep4 .phases_target (by decide)).trans hpt) ((hkeep4 .reason (by decide)).trans hre)
    ((hkeep4 .trail (by decide)).trans htr) ((hkeep4 .trail_pos (by decide)).trans htp)
    ((hkeep4 .glue_used (by decide)).trans hgl)
    (har4 ▸ har) (har4 ▸ hwv4 ▸ hws4 ▸ hmw) (hwv4 ▸ hws4 ▸ hnil) (hlm4 ▸ hlm)
    (har4 ▸ hnd) (har4 ▸ hsrch) (har4 ▸ hpm) (by rw [hC_eq]; exact Nat.le_refl _)
    rfl hlen4 hexps4 (fun _ _ => rfl)

private theorem walk_run_loop_inv_wb {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vs4 vs : ArrVals} {wb' : List (BitVec 8)}
    (inv : WalkRunInv F_cur h0 hW h vs0 vs4 vs) (hwb : wb'.length = vs.walk_best.length) :
    WalkRunInv F_cur h0 hW h vs0 vs4 (vs.set .walk_best wb') :=
  walkRunInv_step_sub inv (sub := [.walk_best]) (by decide)
    (walk_arrLensOk_set inv.lens hwb) inv.exps (by decide)
    (fun a ha => ArrVals.get_set_ne (a := .walk_best) vs (by rintro rfl; exact ha (by decide)) wb')

private theorem walk_run_loop_inv_ws {F_cur : List (List Nat)} {h0 hW h : FullHdr}
    {vs0 vs4 vs : ArrVals} {ws' : List (BitVec 32)}
    (inv : WalkRunInv F_cur h0 hW h vs0 vs4 vs) (hws : ws'.length = vs.wsort.length) :
    WalkRunInv F_cur h0 hW h vs0 vs4 (vs.set .wsort ws') :=
  walkRunInv_step_sub inv (sub := [.wsort]) (by decide)
    (walk_arrLensOk_set inv.lens hws) inv.exps (by decide)
    (fun a ha => ArrVals.get_set_ne (a := .wsort) vs (by rintro rfl; exact ha (by decide)) ws')

private theorem walk_run_inv_set_scr {F_cur : List (List Nat)} {h0 hC hX1 : FullHdr}
    {vs0 vs4 vsX : ArrVals} {scr' : List (BitVec 32)}
    (inv : WalkRunInv F_cur h0 hC hX1 vs0 vs4 vsX)
    (hlen_eq : scr'.length = vsX.scratch_buf.length) (hexps : WalkTblExpsOk scr') :
    WalkRunInv F_cur h0 hC hX1 vs0 vs4 (vsX.set .scratch_buf scr') :=
  walkRunInv_step_sub inv (sub := [.scratch_buf]) (by decide)
    (walk_arrLensOk_set inv.lens hlen_eq) hexps (by decide)
    (fun a ha => ArrVals.get_set_ne (a := .scratch_buf) vsX
      (by rintro rfl; exact ha (by decide)) scr')

private theorem walk_run_inv_pick {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr}
    {vs0 vs4 vsX vsP : ArrVals} (inv : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsX)
    (hlen : ArrLensOk hX1 walkRunArrs vsP) (hexps : WalkTblExpsOk vsP.scratch_buf)
    (hun : ∀ a, a ∉ [.work_stk1, .work_stk2, .scratch_buf] → vsP a = vsX a) :
    WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsP :=
  walkRunInv_step_sub inv (sub := [.work_stk1, .work_stk2, .scratch_buf]) (by decide)
    hlen hexps (by decide) hun

private theorem walk_run_inv_flip {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr}
    {vs0 vs4 vsP vsF : ArrVals} (inv : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsP)
    (hlen : ArrLensOk hX1 walkRunArrs vsF) (hexps : WalkTblExpsOk vsF.scratch_buf)
    (hun : ∀ a, a ∉ [.walk_vals, .scratch_buf] → vsF a = vsP a) :
    WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsF :=
  walkRunInv_step_sub inv (sub := [.walk_vals, .scratch_buf]) (by decide)
    hlen hexps (by decide) hun

private theorem walk_run_inv_save {F_cur : List (List Nat)} {h0 hW hX : FullHdr}
    {vs0 vs4 vsX vsS : ArrVals} (inv : WalkRunInv F_cur h0 hW hX vs0 vs4 vsX)
    (hlen : ArrLensOk hX walkRunArrs vsS)
    (hun : ∀ a, a ∉ [.phases, .walk_best] → vsS a = vsX a) :
    WalkRunInv F_cur h0 hW hX vs0 vs4 vsS :=
  walkRunInv_step_sub inv (sub := [.phases, .walk_best]) (by decide) hlen
    (by
      rw [show vsS.scratch_buf = vsX.scratch_buf from hun .scratch_buf (by decide)]
      exact inv.exps)
    (by decide) hun

private theorem walk_run_hun_set {a0 : ArrayFieldTag} {vs4 vs : ArrVals}
    {xs : List (Val a0.elemTy)} (ha0 : a0 ∈ walkRunLoopArrs)
    (hun : ∀ a, a ∉ walkRunLoopArrs → vs a = vs4 a) :
    ∀ a, a ∉ walkRunLoopArrs → (vs.set a0 xs) a = vs4 a := fun a ha =>
  (ArrVals.get_set_ne (a := a0) vs (by rintro rfl; exact ha ha0) xs).trans (hun a ha)

private theorem walk_run_scr_idx_lt {hC hX : FullHdr} {vsX : ArrVals}
    {rcol uc : BitVec 64} (cnt : BitVec 64)
    (hdr : hX = hC.set_fuel hX.fuel) (hlen : ArrLensOk hX walkRunArrs vsX)
    (huc_pos : 0 < uc.toNat) (huc_le : uc.toNat ≤ (rcol >>> (32 : Nat)).toNat)
    (hcap5 : 2200 + 5 * (rcol >>> (32 : Nat)).toNat ≤ hC.scratch_cap.toNat) :
    2200 + 4 * (rcol >>> (32 : Nat)).toNat + (cnt % uc).toNat < vsX.scratch_buf.length := by
  have hlen_s : vsX.scratch_buf.length = hX.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hsc_eq : hX.scratch_cap = hC.scratch_cap := hdr ▸ rfl
  have h5 : 2200 + 4 * (rcol >>> (32 : Nat)).toNat + (rcol >>> (32 : Nat)).toNat =
      2200 + 5 * (rcol >>> (32 : Nat)).toNat := by rw [Nat.add_assoc, ← Nat.succ_mul]
  rw [hlen_s, hsc_eq]
  exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (BitVec.toNat_umod ▸ Nat.mod_lt _ huc_pos) huc_le) _)
    (h5.symm ▸ hcap5)

private theorem walk_run_leave_dense_early {Γ : Env} {Q : Post []} {X : XPost}
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hC : FullHdr} {hp : BitVec 64}
    {ext0 : List (BitVec 64)} {vs0 vsC vsE : ArrVals} {R : Mem 64 → Prop} {mE : Mem 64}
    (hg0 : M6Geom hp ext0) (hdel0 : h0.delayed_cap.toNat < dimacsBound)
    (hcl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hbdC : WalkHdrBounds hC)
    (hpc : WalkRunPostCol F_cur h0 hC vs0 vsC)
    (hlE : ArrLensOk hC walkRunArrs vsE) (hsubE : ∀ a, a ∉ [.scratch_buf] → vsE a = vsC a)
    (hmE : WalkRunMem hC hp vsE (array64 (hp - 2304#64) ext0 ⋆ R) mE)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X (walkRunLeaveDenseRetExpr hp) mE := by
  rcases hpc with ⟨hC_eq, hun0, ⟨hva, hlv, _, hre, htr, htp, hgl⟩, hmw, hnil, hlm, hpm, hnd,
    hsrch, har⟩
  have hunE : ∀ a, a ∉ walkRunArrs → vsE a = vs0 a := fun a ha =>
    (hsubE a fun h => ha (by rcases List.mem_singleton.mp h with rfl; decide)).trans (hun0 a ha)
  have harE : vsE.arena = vsC.arena := hsubE .arena (by decide)
  have hwvE : vsE.watch_vec = vsC.watch_vec := hsubE .watch_vec (by decide)
  have hwsE : vsE.watch_stk = vsC.watch_stk := hsubE .watch_stk (by decide)
  have hlmE : vsE.lit_mark = vsC.lit_mark := hsubE .lit_mark (by decide)
  refine walk_run_leave_dense_ret_wp hWl hSp hg0 hdel0 hcl0 hdm0 hcw0 (by rw [hC_eq]; rfl)
    hbdC hlE hunE ((hsubE .values (by decide)).trans hva) ((hsubE .level (by decide)).trans hlv)
    ((hsubE .reason (by decide)).trans hre) ((hsubE .trail (by decide)).trans htr)
    ((hsubE .trail_pos (by decide)).trans htp)
    (by rw [show vsE.glue_used = vsC.glue_used from hsubE .glue_used (by decide), hgl])
    (harE ▸ har) (harE ▸ hwvE ▸ hwsE ▸ hmw) (hwvE ▸ hwsE ▸ hnil) (hlmE ▸ hlm)
    (harE ▸ hnd) (harE ▸ hsrch) (harE ▸ hpm) (by rw [hC_eq]; exact Nat.le_refl _) hmE hQ

private theorem walk_run_leave_dense_inv {Γ : Env} {Q : Post []} {X : XPost}
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 hC hX : FullHdr} {hp : BitVec 64}
    {ext1 : List (BitVec 64)} {vs0 vsC vs4 vsS : ArrVals} {R : Mem 64 → Prop} {mS : Mem 64}
    (hg1 : M6Geom hp ext1) (hdel0 : h0.delayed_cap.toNat < dimacsBound)
    (hcl0 : h0.cur_level = 0#64) (hdm0 : h0.dense_mode = 0#64)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpc : WalkRunPostCol F_cur h0 hC vs0 vsC)
    (invS : WalkRunInv F_cur h0 hC hX vs0 vs4 vsS)
    (hmS : WalkRunMem hX hp vsS (array64 (hp - 2304#64) ext1 ⋆ R) mS)
    (hQ : WalkRunPostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X (walkRunLeaveDenseRetExpr hp) mS :=
  walk_run_leave_dense_ret_wp hWl hSp hg1 hdel0 hcl0 hdm0 hcw0
    (by rw [invS.hdr_eq, hpc.1]; rfl) invS.bounds invS.lens invS.unowned
    invS.vals_eq invS.lvl_eq invS.reason_eq invS.trail_eq invS.trail_pos_eq
    (congrArg (fun x => x[23]?) invS.glue_eq) invS.clauses invS.watches invS.nil_large
    invS.lit_marks invS.nodup invS.srch invS.perm invS.fuel_le hmS hQ

/-! ## 2. Compact `O(1)` Head-Step & Memory Combinators -/

private noncomputable def wrOp1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t) : Op Val [u] :=
  { sig := [t], code := c, args := (a, ()) }
private noncomputable def wrOp2 {t u : Ty} (c : OpCode [t, t] [u])
    (a b : Arg Val t) : Op Val [u] :=
  { sig := [t, t], code := c, args := (a, b, ()) }

private noncomputable def wrRebuildBestAst {rs : List Ty} (h0 hW : FullHdr) (k : BitVec 64)
    (Jloop : Cont [i64]) (Jdone : Cont [i64, i64, .bool]) : Expr Val Cont rs :=
  .let_ (wrOp2 (.cmp .ult i64 .bool rfl) (.var k) (.var h0.cur_vars)) fun p =>
  .jnz (.var p.1)
    (.let_ (wrOp2 (.add i64) (.var hW.walk_best) (.var k)) fun pa =>
     .let_ (wrOp1 (.sext 32 64) (.imm 1#32)) fun s =>
     .let_ (wrOp2 (.shl i64) (.var k) (.var s.1)) fun sk =>
     .let_ (wrOp2 (.add i64) (.var hW.walk_vals) (.var sk.1)) fun pv =>
     .load i8 (.var pv.1) fun ld =>
     .store (t := i8) (.var ld) (.var pa.1)
       (.let_ (wrOp2 (.add i64) (.var k) (.imm 1#64)) fun k1 => .jump Jloop (.var k1.1, ())))
    (.jump Jdone (.imm 0#64, .imm 0#64, .imm true, ()))

private noncomputable def wrFlushK2Ast {rs : List Ty} (hW : FullHdr) (bp nlen k2 : BitVec 64)
    (tok : Bool) (Jloop : Cont [i64]) (Jdone : Cont [i64, i64, .bool]) : Expr Val Cont rs :=
  .let_ (wrOp2 (.cmp .ult i64 .bool rfl) (.var k2) (.var nlen)) fun c =>
  .jnz (.var c.1)
    (.let_ (wrOp2 (.mul i64) (.var k2) (.imm 4#64)) fun o1 =>
     .let_ (wrOp2 (.add i64) (.var hW.wsort) (.var o1.1)) fun a1 =>
     .let_ (wrOp2 (.add i64) (.var bp) (.var k2)) fun s =>
     .let_ (wrOp2 (.mul i64) (.var s.1) (.imm 4#64)) fun o2 =>
     .let_ (wrOp2 (.add i64) (.var hW.wsort) (.var o2.1)) fun a2 =>
     .load i32 (.var a2.1) fun ld =>
     .store (t := i32) (.var ld) (.var a1.1)
       (.let_ (wrOp2 (.add i64) (.var k2) (.imm 1#64)) fun k1 => .jump Jloop (.var k1.1, ())))
    (.jump Jdone (.var nlen, .imm 0#64, .var tok, ()))

private noncomputable def wrFlushK1Ast {rs : List Ty} (h0 hW : FullHdr) (bp k : BitVec 64)
    (Jloop : Cont [i64]) (elseExpr : Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (wrOp2 (.cmp .ult i64 .bool rfl) (.var k) (.var bp)) fun c =>
  .jnz (.var c.1)
    (.let_ (wrOp2 (.mul i64) (.var k) (.imm 4#64)) fun o1 =>
     .let_ (wrOp2 (.add i64) (.var hW.wsort) (.var o1.1)) fun a1 =>
     .load i32 (.var a1.1) fun bv =>
     .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         .let_ (wrOp2 (.add i64) (.var k) (.imm 1#64)) fun k1 => .jump Jloop (.var k1.1, ()))
       Blocks.nil) fun Js =>
     .let_ (wrOp1 (.zext 32 64) (.var bv)) fun bvz =>
     .let_ (wrOp2 (.cmp .ult i64 .bool rfl) (.var bvz.1) (.var h0.cur_vars)) fun cb =>
     .jnz (.var cb.1)
       (.let_ (wrOp1 (.zext 32 64) (.var bv)) fun bvz1 =>
        .let_ (wrOp2 (.add i64) (.var hW.walk_best) (.var bvz1.1)) fun pa =>
        .group (sig := [[i32]]) (fun _ => Blocks.cons (fun pw =>
            .let_ (wrOp1 (.trunc 32 8) (.var pw.1)) fun t8 =>
            .store (t := i8) (.var t8.1) (.var pa.1) (.jump Js.1 ())) Blocks.nil) fun Jw =>
          .let_ (wrOp1 (.zext 32 64) (.var bv)) fun bvz2 =>
          .let_ (wrOp2 (.add i64) (.var hW.walk_best) (.var bvz2.1)) fun pa2 =>
          .load i8 (.var pa2.1) fun ld =>
          .let_ (wrOp1 (.trunc 32 8) (.imm 0#32)) fun z8 =>
          .let_ (wrOp1 (.sext 8 32) (.var ld)) fun s1 =>
          .let_ (wrOp1 (.sext 8 32) (.var z8.1)) fun s2 =>
          .let_ (wrOp2 (.cmp .slt i32 .bool rfl) (.var s1.1) (.var s2.1)) fun cs =>
          .jnz (.var cs.1)
            (.let_ (wrOp1 (.trunc 32 8) (.imm 1#32)) fun o8 =>
             .let_ (wrOp1 (.sext 8 32) (.var o8.1)) fun o32 => .jump Jw.1 (.var o32.1, ()))
            (.let_ (wrOp1 (.neg i32) (.imm 1#32)) fun n1 =>
             .let_ (wrOp1 (.trunc 32 8) (.var n1.1)) fun n8 =>
             .let_ (wrOp1 (.sext 8 32) (.var n8.1)) fun n32 => .jump Jw.1 (.var n32.1, ())))
       (.jump Js.1 ()))
    elseExpr

private noncomputable def wrIfTrailOkAst {rs : List Ty} (h0 hW : FullHdr) (limit tl bp : BitVec 64)
    (fv : Val i32) (tok : Bool) (J : Cont [i64, i64, .bool]) : Expr Val Cont rs :=
  .jnz (.var tok)
    (.group (sig := [[i64, i64, .bool]]) (fun _ => Blocks.cons (fun p =>
        .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p1 =>
            .jump J (.var p1.1, .var p.2.1, .var p.2.2.1, ())) Blocks.nil) fun Jt =>
        .jnz (.var p.2.2.1)
          (.let_ (wrOp2 (.cmp .ult i64 .bool rfl) (.var p.1) (.var limit)) fun cl =>
           .jnz (.var cl.1)
             (.let_ (wrOp2 (.mul i64) (.var p.1) (.imm 4#64)) fun o =>
              .let_ (wrOp2 (.add i64) (.var hW.wsort) (.var o.1)) fun a =>
              .store (t := i32) (.var fv) (.var a.1)
                (.let_ (wrOp2 (.add i64) (.var p.1) (.imm 1#64)) fun t1 =>
                  .jump Jt.1 (.var t1.1, ())))
             (.jump Jt.1 (.var p.1, ())))
          (.jump Jt.1 (.var p.1, ()))) Blocks.nil) fun Js =>
      .let_ (wrOp2 (.cmp .uge i64 .bool rfl) (.var tl) (.var limit)) fun cg =>
      .jnz (.var cg.1)
        (.group (sig := [[i64, i64, .bool]]) (fun _ => Blocks.cons (fun p =>
            .jump Js.1 (.var p.1, .var p.2.1, .var p.2.2.1, ())) Blocks.nil) fun Jf =>
          .let_ (wrOp2 (.cmp .ugt i64 .bool rfl) (.var bp) (.imm 0#64)) fun c1 =>
          .jnz (.var c1.1)
            (.let_ (wrOp2 (.cmp .ule i64 .bool rfl) (.var bp) (.var tl)) fun c2 =>
             .jnz (.var c2.1)
               (.let_ (wrOp2 (.cmp .ule i64 .bool rfl) (.var tl) (.var limit)) fun c3 =>
                .jnz (.var c3.1)
                  (.group (sig := [[i64]]) (fun J1 => Blocks.cons (fun pk =>
                      wrFlushK1Ast h0 hW bp pk.1 J1.1
                        (.let_ (wrOp2 (.sub i64) (.var tl) (.var bp)) fun nl =>
                         .group (sig := [[i64]]) (fun J2 => Blocks.cons (fun pk2 =>
                             wrFlushK2Ast hW bp nl.1 pk2.1 tok J2.1 Jf.1) Blocks.nil)
                           fun J2 => .jump J2.1 (.imm 0#64, ()))) Blocks.nil)
                    fun J1 => .jump J1.1 (.imm 0#64, ()))
                  (.jump Jf.1 (.imm 0#64, .imm 0#64, .imm false, ())))
               (.jump Jf.1 (.imm 0#64, .imm 0#64, .imm false, ())))
            (.jump Jf.1 (.imm 0#64, .imm 0#64, .imm false, ())))
        (.jump Js.1 (.var tl, .var bp, .var tok, ())))
    (.jump J (.var tl, .var bp, .var tok, ()))

private noncomputable def wrPostFlipAst {rs : List Ty} (h0 hW : FullHdr)
    (limit ulen' tl bp bu fl' ws' : BitVec 64) (fv : Val i32) (tok : Bool)
    (L : Cont [i64, i64, i64, i64, .bool, i64, i64]) : Expr Val Cont rs :=
  .group (sig := [[i64, i64, .bool]]) (fun _ => Blocks.cons (fun p =>
      .group (sig := [[i64, i64, i64, .bool]]) (fun _ => Blocks.cons (fun p1 =>
          .jump L (.var ulen', .var p1.1, .var p1.2.1, .var p1.2.2.1, .var p1.2.2.2.1,
            .var fl', .var ws', ())) Blocks.nil) fun Jb =>
      .let_ (wrOp2 (.cmp .ult i64 .bool rfl) (.var ulen') (.var bu)) fun cu =>
      .jnz (.var cu.1)
        (.group (sig := [[i64, i64, .bool]]) (fun _ => Blocks.cons (fun p2 =>
            .jump Jb.1 (.var p2.1, .var p2.2.1, .var ulen', .var p2.2.2.1, ())) Blocks.nil)
          fun Jr =>
          .jnz (.var p.2.2.1)
            (.jump Jr.1 (.var p.1, .var p.1, .var p.2.2.1, ()))
            (.group (sig := [[i64]]) (fun Jk => Blocks.cons (fun pk =>
                wrRebuildBestAst h0 hW pk.1 Jk.1 Jr.1) Blocks.nil)
              fun Jk => .jump Jk.1 (.imm 0#64, ())))
        (.jump Jb.1 (.var p.1, .var p.2.1, .var bu, .var p.2.2.1, ()))) Blocks.nil)
    fun Js => wrIfTrailOkAst h0 hW limit tl bp fv tok Js.1

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem wr_ld_hdr_mem {h : FullHdr} {hp val : BitVec 64} {off : Nat} {vs : ArrVals}
    {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : WalkRunMem h hp vs R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (wrOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, wr_ld_l hm fun a => wr_ld_l a (wr_hdr_ld_base hoff hslice), hk⟩

private theorem wr_ld_hdr_loop {h : FullHdr} {hp val : BitVec 64} {off : Nat} {vs4 vs : ArrVals}
    {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : WalkRunLoopMem h hp vs4 vs R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (wrOp2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off))) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, wr_ld_l3 hm fun a => wr_ld_l3 a fun a =>
    wr_ld_l a (wr_hdr_ld_base hoff hslice), hk⟩

private theorem wr_st_fuel_loop {h : FullHdr} {hp fl' : BitVec 64} {vs4 vs : ArrVals}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : WalkRunLoopMem h hp vs4 vs R m)
    (hk : ∀ m', WalkRunLoopMem (h.set_fuel fl') hp vs4 vs R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (wrOp2 (.add i64) (.var hp) (.imm 168#64)) fun p =>
      .store (t := i64) (.var fl') (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hs := wr_st_l3 hm fun a => wr_st_l3 a fun a => wr_st_l a
    (wr_hdr_st_base (h0 := h) (h1 := h.set_fuel fl') (by decide) h.slice_fuel
      (h.set_fuel_toBytes fl'))
  refine ⟨hs.1, hk _ ?_⟩
  unfold WalkRunLoopMem; rw [← ArrSet.congr_hdr (rfl : h.CfgEq (h.set_fuel fl'))]; exact hs.2

private theorem wr_ld_wv_loop {h : FullHdr} {hp base idx : BitVec 64} {n : Nat}
    {vs4 vs : ArrVals} {R : Mem 64 → Prop} {k : Val i8 → Expr Val Cont rs}
    (hb : h.walk_vals = base) (hn : idx.toNat = n) (hlt : n < vs.walk_vals.length)
    (hm : WalkRunLoopMem h hp vs4 vs R m) (hk : wp Γ Q X (k (vs.walk_vals[n]'hlt)) m) :
    wp Γ Q X (.let_ (wrOp2 (.add i64) (.var base) (.var idx)) fun p => .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨vs.walk_vals[n]'hlt, hb ▸ (wr_addr1 hn).symm ▸
    wr_ld_l3 hm fun a => wr_ld_l3 a fun a => wr_ld_r (t := i8) (by decide) hlt a, hk⟩

private theorem wr_ld_wb_loop {h : FullHdr} {hp base idx : BitVec 64} {n : Nat}
    {vs4 vs : ArrVals} {R : Mem 64 → Prop} {k : Val i8 → Expr Val Cont rs}
    (hb : h.walk_best = base) (hn : idx.toNat = n) (hlt : n < vs.walk_best.length)
    (hm : WalkRunLoopMem h hp vs4 vs R m) (hk : wp Γ Q X (k (vs.walk_best[n]'hlt)) m) :
    wp Γ Q X (.let_ (wrOp2 (.add i64) (.var base) (.var idx)) fun p => .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨vs.walk_best[n]'hlt, hb ▸ (wr_addr1 hn).symm ▸
    wr_ld_l3 hm fun a => wr_ld_l a fun a => wr_ld_l a fun a =>
      wr_ld_r (t := i8) (by decide) hlt a, hk⟩

private theorem wr_st_wb_at {h : FullHdr} {hp base idx : BitVec 64} {n : Nat} {v : Arg Val i8}
    {vs4 vs : ArrVals} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hb : h.walk_best = base) (hn : idx.toNat = n) (hlt : n < vs.walk_best.length)
    (hm : WalkRunLoopMem h hp vs4 vs R m)
    (hk : ∀ m', WalkRunLoopMem h hp vs4 (vs.set .walk_best (vs.walk_best.set n v.val)) R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) v (.var (base + idx)) k) m :=
  let hs := wr_st_l3 hm fun a => wr_st_l a fun a => wr_st_l a fun a =>
    wr_st_r (t := i8) v.val (by decide) hlt a
  ⟨hb ▸ (wr_addr1 hn).symm ▸ hs.1, hk _ (hb ▸ (wr_addr1 hn).symm ▸ hs.2)⟩

private theorem wr_ld_ws_loop {h : FullHdr} {hp base idx : BitVec 64} {n : Nat}
    {vs4 vs : ArrVals} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hb : h.wsort = base) (hn : idx.toNat = n) (hlt : n < vs.wsort.length)
    (hm : WalkRunLoopMem h hp vs4 vs R m) (hk : wp Γ Q X (k (vs.wsort[n]'hlt)) m) :
    wp Γ Q X (.let_ (wrOp2 (.mul i64) (.var idx) (.imm 4#64)) fun o =>
      .let_ (wrOp2 (.add i64) (.var base) (.var o.1)) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨vs.wsort[n]'hlt, hb ▸ (wr_addr4 hn).symm ▸
    wr_ld_l3 hm fun a => wr_ld_l a fun a => wr_ld_r (t := i32) (by decide) hlt a, hk⟩

private theorem wr_st_ws_at {h : FullHdr} {hp base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {vs4 vs : ArrVals} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hb : h.wsort = base) (hn : idx.toNat = n) (hlt : n < vs.wsort.length)
    (hm : WalkRunLoopMem h hp vs4 vs R m)
    (hk : ∀ m', WalkRunLoopMem h hp vs4 (vs.set .wsort (vs.wsort.set n v.val)) R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (base + idx * 4#64)) k) m :=
  let hs := wr_st_l3 hm fun a => wr_st_l a fun a => wr_st_r (t := i32) v.val (by decide) hlt a
  ⟨hb ▸ (wr_addr4 hn).symm ▸ hs.1, hk _ (hb ▸ (wr_addr4 hn).symm ▸ hs.2)⟩

private theorem wr_ld_scr_loop {h : FullHdr} {hp base idx : BitVec 64} {n : Nat}
    {vs4 vs : ArrVals} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hb : h.scratch_buf = base) (hn : idx.toNat = n) (hlt : n < vs.scratch_buf.length)
    (hm : WalkRunLoopMem h hp vs4 vs R m) (hk : wp Γ Q X (k (vs.scratch_buf[n]'hlt)) m) :
    wp Γ Q X (.let_ (wrOp2 (.mul i64) (.var idx) (.imm 4#64)) fun o =>
      .let_ (wrOp2 (.add i64) (.var base) (.var o.1)) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨vs.scratch_buf[n]'hlt, hb ▸ (wr_addr4 hn).symm ▸
    wr_ld_l hm fun a => wr_ld_r (t := i32) (by decide) hlt a, hk⟩

private theorem wr_scr_split (base : BitVec 64) (scr : List (BitVec 32)) (hle : 2200 ≤ scr.length) :
    array (t := i32) base scr =
      (array64 base (packU32ToU64 (scr.take 2200)) ⋆
        array (t := i32) (base + 8800#64) (scr.drop 2200)) := by
  have hsp := array_i32_split_at base scr 2200 hle
  have hpk := array_i32_eq_array64_pack base (scr.take 2200) (by rw [List.length_take_of_le hle])
  rw [hpk] at hsp; exact hsp

private theorem wr_scr_unsplit (base : BitVec 64) (tbl : List (BitVec 64)) (tail : List (BitVec 32))
    (htbl : tbl.length = 1100) :
    (array64 base tbl ⋆ array (t := i32) (base + 8800#64) tail) =
      array (t := i32) base (unpackU64ToU32 tbl ++ tail) := by
  have hun := array_append (t := i32) base (unpackU64ToU32 tbl) tail
  have hlen : (unpackU64ToU32 tbl).length = 2200 := by rw [unpackU64ToU32_length, htbl]
  rw [hlen] at hun
  rw [array64_eq_array_i32_unpack]; exact hun.symm

private theorem wr_tbl1083_ld {h : FullHdr} {hp : BitVec 64} {vs4 vs : ArrVals}
    {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hle : 2200 ≤ vs.scratch_buf.length) (hm : WalkRunLoopMem h hp vs4 vs R m)
    (hk : ∀ (cnt : BitVec 64),
      cnt = (packU32ToU64 (vs.scratch_buf.take 2200))[1083]'(by
        rw [packU32ToU64_length, List.length_take_of_le hle]; exact by decide) →
      wp Γ Q X (k cnt) m) :
    wp Γ Q X
      (.let_ (wrOp2 (.mul i64) (.imm 1083#64) (.imm 8#64)) fun o1 =>
       .let_ (wrOp2 (.add i64) (.var h.scratch_buf) (.var o1.1)) fun a1 =>
       .load i64 (.var a1.1) k) m := by
  let tbl := packU32ToU64 (vs.scratch_buf.take 2200)
  have h1083 : 1083 < tbl.length := by
    dsimp only [tbl]; rw [packU32ToU64_length, List.length_take_of_le hle]; exact by decide
  have haddr : h.scratch_buf + 1083#64 * 8#64 =
      h.scratch_buf + BitVec.ofNat 64 (i64.bytes * 1083) := rfl
  have hld : loadVal m i64 (h.scratch_buf + 1083#64 * 8#64) = some (tbl[1083]'h1083) :=
    haddr.symm ▸ wr_ld_l hm fun a => wr_ld_r_gen a fun {m1} h1 => by
      rw [wr_scr_split _ _ hle, array64_eq_array] at h1
      exact loadVal_array (t := i64) (by decide) h1083 h1
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨tbl[1083]'h1083, hld, hk _ rfl⟩

private theorem wr_tbl1083_st {h : FullHdr} {hp : BitVec 64} {vs4 vs : ArrVals}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hle : 2200 ≤ vs.scratch_buf.length) (hexps : WalkTblExpsOk vs.scratch_buf)
    (hm : WalkRunLoopMem h hp vs4 vs R m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = vs.scratch_buf.length → WalkTblExpsOk scr' →
      WalkRunLoopMem h hp vs4 { vs with scratch_buf := scr' } R m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (wrOp2 (.mul i64) (.imm 1083#64) (.imm 8#64)) fun o2 =>
       .let_ (wrOp2 (.add i64) (.var h.scratch_buf) (.var o2.1)) fun a2 =>
       .let_ (wrOp2 (.mul i64) (.imm 1083#64) (.imm 8#64)) fun o3 =>
       .let_ (wrOp2 (.add i64) (.var h.scratch_buf) (.var o3.1)) fun a3 =>
       .load i64 (.var a3.1) fun t2 =>
       .let_ (wrOp2 (.add i64) (.var t2) (.imm 2#64)) fun t3 =>
       .store (t := i64) (.var t3.1) (.var a2.1) k) m := by
  let tbl := packU32ToU64 (vs.scratch_buf.take 2200)
  have htbl_len : tbl.length = 1100 := by
    dsimp only [tbl]; rw [packU32ToU64_length, List.length_take_of_le hle]
  have h1083 : 1083 < tbl.length := htbl_len.symm ▸ (by decide)
  have haddr : h.scratch_buf + 1083#64 * 8#64 =
      h.scratch_buf + BitVec.ofNat 64 (i64.bytes * 1083) := rfl
  have hld : loadVal m i64 (h.scratch_buf + 1083#64 * 8#64) = some (tbl[1083]'h1083) :=
    haddr.symm ▸ wr_ld_l hm fun a => wr_ld_r_gen a fun {m1} h1 => by
      rw [wr_scr_split _ _ hle, array64_eq_array] at h1
      exact loadVal_array (t := i64) (by decide) h1083 h1
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨tbl[1083]'h1083, hld, head_wp_add rfl rfl ?_⟩
  let tbl' := tbl.set 1083 (tbl[1083]'h1083 + 2#64)
  let scr' := unpackU64ToU32 tbl' ++ vs.scratch_buf.drop 2200
  have htbl'_len : tbl'.length = 1100 := List.length_set.trans htbl_len
  have hscr'_len : scr'.length = vs.scratch_buf.length := by
    dsimp only [scr']; rw [List.length_append, unpackU64ToU32_length, htbl'_len, List.length_drop]
    exact Nat.add_sub_of_le hle
  have hexp' : WalkTblExpsOk scr' :=
    walkTblExpsOk_unpackU64ToU32 (htbl'_len.symm ▸ (by decide)) <| by
      dsimp only [tbl']; rw [List.getElem?_set_ne (by decide)]
      exact walkTblExpsOk_to_tbl1080 hexps hle
  have hst : storeOk m i64 (h.scratch_buf + 1083#64 * 8#64) ∧
      WalkRunLoopMem h hp vs4 { vs with scratch_buf := scr' } R
        (storeMem m i64 (h.scratch_buf + 1083#64 * 8#64) (tbl[1083]'h1083 + 2#64)) :=
    wr_st_l hm fun a => wr_st_r_gen a fun {m1} h1 => by
      rw [wr_scr_split h.scratch_buf vs.scratch_buf hle, array64_eq_array] at h1
      have hst1 := store_array (t := i64) (tbl[1083]'h1083 + 2#64) (by decide) h1083 h1
      refine ⟨haddr.symm ▸ hst1.1, ?_⟩
      have hst2 := hst1.2
      rw [← array64_eq_array h.scratch_buf tbl',
        wr_scr_unsplit h.scratch_buf tbl' (vs.scratch_buf.drop 2200) htbl'_len] at hst2
      rw [haddr]; exact hst2
  exact ⟨hst.1, hk scr' _ hscr'_len hexp' hst.2⟩

private theorem wr_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (wrOp2 (.cmp .eq (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem wr_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (wrOp2 (.cmp .ne (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem wr_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (wrOp2 (.cmp .ult (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem wr_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (wrOp2 (.cmp .ule (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem wr_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (wrOp2 (.cmp .ugt (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem wr_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (wrOp2 (.cmp .uge (.bits n) .bool rfl) a b) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

end HeadKit

/-! ## 3. Factored Trail-Flush & Best-Rebuild WP Proofs -/

private theorem walk_run_rebuild_best_body_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsL : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {k : BitVec 64} {mL : Mem 64}
    {Jloop : Cont [i64]} {Jdone : Cont [i64, i64, .bool]}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hwv1 : hX1.walk_vals = hW.walk_vals) (hwb1 : hX1.walk_best = hW.walk_best)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hunL : ∀ a, a ∉ walkRunLoopArrs → vsL a = vs4 a)
    (invL : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsL)
    (hmL : WalkRunLoopMem hX1 hp vs4 vsL R mL)
    (ihK : ∀ k' m'', hX1.cur_vars.toNat - k'.toNat < hX1.cur_vars.toNat - k.toNat →
      WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R hX1.cur_vars.toNat k' m'' → Jloop (k', ()) m'')
    (hdone : Jdone (0#64, 0#64, true, ()) mL) :
    wp Γ Q X (wrRebuildBestAst h0 hW k Jloop Jdone) mL := by
  unfold wrRebuildBestAst
  refine wr_jnz_ult rfl rfl (fun hk_lt0 => ?_) (fun _ => head_wp_jump rfl rfl hdone)
  have hk_lt : k.toNat < hX1.cur_vars.toNat := hcv1.symm ▸ hk_lt0
  have hk_mv : k.toNat < h0.max_vars.toNat := Nat.lt_of_lt_of_le hk_lt0 hcv_le0
  have hwb_len : vsL.walk_best.length = h0.max_vars.toNat :=
    hmx1 ▸ invL.lens .walk_best (by decide)
  have hwv_len : vsL.walk_vals.length = 2 * h0.max_vars.toNat :=
    hmx1 ▸ invL.lens .walk_vals (by decide)
  have h2k_lt : 2 * k.toNat < vsL.walk_vals.length :=
    hwv_len.symm ▸ Nat.mul_lt_mul_of_pos_left hk_mv (by decide)
  have h2k_n : (k <<< (1 : Nat)).toNat = 2 * k.toNat :=
    wr_shl1_toNat (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hk_mv (by decide)) (wr_2mv_lt64 hmx0))
  refine head_wp_add rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := k) (c := 1) rfl (by decide) <|
    wr_ld_wv_loop hwv1 h2k_n h2k_lt hmL <|
    wr_st_wb_at hwb1 rfl (hwb_len.symm ▸ hk_mv) hmL fun m' hm' => head_wp_add rfl rfl <|
    head_wp_jump rfl rfl ?_
  have hk1 : (k + 1#64).toNat = k.toNat + 1 := wr_add1_lt hk_lt
  exact ihK (k + 1#64) m' (hk1 ▸ wr_sub_succ hk_lt)
    ⟨hk1 ▸ Nat.succ_le_of_lt hk_lt, _, walk_run_hun_set (by decide) hunL,
     walk_run_loop_inv_wb invL List.length_set, hm'⟩

private theorem walk_run_flush_k2_body_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsS : ArrVals}
    {hp bp tl limit k2 : BitVec 64} {tok : Bool} {R : Mem 64 → Prop} {mS : Mem 64}
    {Jloop : Cont [i64]} {Jdone : Cont [i64, i64, .bool]}
    (hmx1 : hX1.max_vars = h0.max_vars) (hwso1 : hX1.wsort = hW.wsort)
    (hmx0 : h0.max_vars.toNat < 2 * dimacsBound) (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (hbp_tl : bp.toNat ≤ tl.toNat) (htl_lim : tl.toNat ≤ limit.toNat)
    (hunS : ∀ a, a ∉ walkRunLoopArrs → vsS a = vs4 a)
    (invS : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsS)
    (hmS : WalkRunLoopMem hX1 hp vs4 vsS R mS)
    (ihS : ∀ k2' m'', (tl - bp).toNat - k2'.toNat < (tl - bp).toNat - k2.toNat →
      WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R (tl - bp).toNat k2' m'' → Jloop (k2', ()) m'')
    (hdone : Jdone (tl - bp, 0#64, tok, ()) mS) :
    wp Γ Q X (wrFlushK2Ast hW bp (tl - bp) k2 tok Jloop Jdone) mS := by
  unfold wrFlushK2Ast
  refine wr_jnz_ult rfl rfl (fun hk2_lt => ?_) (fun _ => head_wp_jump rfl rfl hdone)
  have hsub : (tl - bp).toNat = tl.toNat - bp.toNat := wr_sub64 hbp_tl
  have hws_len : vsS.wsort.length = 2 * h0.max_vars.toNat := hmx1 ▸ invS.lens .wsort (by decide)
  have hk2_sub : k2.toNat < tl.toNat - bp.toNat := hsub ▸ hk2_lt
  have hbk_lt_tl : bp.toNat + k2.toNat < tl.toNat :=
    Nat.add_comm k2.toNat bp.toNat ▸ Nat.add_lt_of_lt_sub hk2_sub
  have htl_2mv : tl.toNat ≤ 2 * h0.max_vars.toNat := Nat.le_trans htl_lim hwcap
  have hbk_ws : bp.toNat + k2.toNat < vsS.wsort.length :=
    hws_len.symm ▸ Nat.lt_of_lt_of_le hbk_lt_tl htl_2mv
  have hk2_ws : k2.toNat < vsS.wsort.length := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbk_ws
  have hadd : (bp + k2).toNat = bp.toNat + k2.toNat :=
    wr_add64 (Nat.lt_trans (Nat.lt_of_lt_of_le hbk_lt_tl htl_2mv) (wr_2mv_lt64 hmx0))
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    wr_ld_ws_loop hwso1 hadd hbk_ws hmS <|
    wr_st_ws_at hwso1 rfl hk2_ws hmS fun m' hm' => head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
  have hk2' : (k2 + 1#64).toNat = k2.toNat + 1 := wr_add1_lt hk2_lt
  exact ihS (k2 + 1#64) m' (hk2' ▸ wr_sub_succ hk2_lt)
    ⟨hk2' ▸ Nat.succ_le_of_lt hk2_lt, _, walk_run_hun_set (by decide) hunS,
     walk_run_loop_inv_ws invS List.length_set, hm'⟩

private theorem walk_run_flush_k1_body_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsK : ArrVals}
    {hp bp tl limit k : BitVec 64} {R : Mem 64 → Prop} {mK : Mem 64}
    {Jloop : Cont [i64]} {elseExpr : Expr Val Cont rs}
    (hmx1 : hX1.max_vars = h0.max_vars)
    (hwb1 : hX1.walk_best = hW.walk_best) (hwso1 : hX1.wsort = hW.wsort)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (hbp_tl : bp.toNat ≤ tl.toNat) (htl_lim : tl.toNat ≤ limit.toNat)
    (hunK : ∀ a, a ∉ walkRunLoopArrs → vsK a = vs4 a)
    (invK : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsK)
    (hmK : WalkRunLoopMem hX1 hp vs4 vsK R mK)
    (ihK : ∀ k' m'', bp.toNat - k'.toNat < bp.toNat - k.toNat →
      WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R bp.toNat k' m'' → Jloop (k', ()) m'')
    (helse : wp Γ Q X elseExpr mK) :
    wp Γ Q X (wrFlushK1Ast h0 hW bp k Jloop elseExpr) mK := by
  unfold wrFlushK1Ast
  refine wr_jnz_ult rfl rfl (fun hk_lt => ?_) (fun _ => helse)
  have hws_len : vsK.wsort.length = 2 * h0.max_vars.toNat := hmx1 ▸ invK.lens .wsort (by decide)
  have hk_ws : k.toNat < vsK.wsort.length :=
    hws_len.symm ▸ Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hbp_tl (Nat.le_trans htl_lim hwcap))
  refine wr_ld_ws_loop hwso1 rfl hk_ws hmK ?_
  refine wp_join0 (fun mN => ∃ vsN, (∀ a, a ∉ walkRunLoopArrs → vsN a = vs4 a) ∧
      WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsN ∧ WalkRunLoopMem hX1 hp vs4 vsN R mN) ?_ ?_
  · rintro _ mN ⟨vsN, hunN, invN, hmN⟩; rw [Blocks.get_here]
    have hk1 : (k + 1#64).toNat = k.toNat + 1 := wr_add1_lt hk_lt
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihK (k + 1#64) mN
      (hk1 ▸ wr_sub_succ hk_lt) ⟨hk1 ▸ Nat.succ_le_of_lt hk_lt, vsN, hunN, invN, hmN⟩
  · intro _ hJs
    refine head_wp_zext rfl (by decide) <| wr_jnz_ult rfl rfl (fun hbv_lt => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJs mK ⟨vsK, hunK, invK, hmK⟩)
    have hwb_len : vsK.walk_best.length = h0.max_vars.toNat :=
      hmx1 ▸ invK.lens .walk_best (by decide)
    have hbv_wb : (vsK.wsort[k.toNat]'hk_ws).toNat < vsK.walk_best.length :=
      hwb_len.symm ▸ Nat.lt_of_lt_of_le (wr_z64 _ ▸ hbv_lt) hcv_le0
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
    refine wp_join_group (ts := [i32]) (fun _ mM => mM = mK) ?_ ?_
    · rintro _ ⟨w, ⟨⟩⟩ mM rfl; rw [Blocks.get_here]
      exact head_wp_trunc rfl (by decide) <| wr_st_wb_at hwb1 (wr_z64 _) hbv_wb hmK fun mW' hmW' =>
        head_wp_jump rfl rfl <| hJs mW' ⟨_, walk_run_hun_set (by decide) hunK,
          walk_run_loop_inv_wb invK List.length_set, hmW'⟩
    · intro _ hJw
      exact head_wp_zext rfl (by decide) <| wr_ld_wb_loop hwb1 (wr_z64 _) hbv_wb hmK <|
        head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_sext rfl (by decide) <| head_wp_cmp_slt rfl rfl <| head_wp_jnz rfl
          (fun _ => head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
            head_wp_jump rfl rfl (hJw _ mK rfl))
          (fun _ => head_wp_neg rfl <| head_wp_trunc rfl (by decide) <|
            head_wp_sext rfl (by decide) <| head_wp_jump rfl rfl (hJw _ mK rfl))

private theorem walk_run_if_trail_ok_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsF : ArrVals}
    {hp limit tl bp : BitVec 64} {fv : Val i32} {tok : Bool} {R : Mem 64 → Prop} {mF : Mem 64}
    {J : Cont [i64, i64, .bool]}
    (hmx1 : hX1.max_vars = h0.max_vars)
    (hwb1 : hX1.walk_best = hW.walk_best) (hwso1 : hX1.wsort = hW.wsort)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (htl_le : tl.toNat ≤ limit.toNat) (hbp_le : tok = true → bp.toNat ≤ tl.toNat)
    (hunF4 : ∀ a, a ∉ walkRunLoopArrs → vsF a = vs4 a)
    (invF : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsF)
    (hmF : WalkRunLoopMem hX1 hp vs4 vsF R mF)
    (hJ : ∀ xs m,
      WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R xs.1 xs.2.1 xs.2.2.1 m → J xs m) :
    wp Γ Q X (wrIfTrailOkAst h0 hW limit tl bp fv tok J) mF := by
  unfold wrIfTrailOkAst
  refine head_wp_jnz rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJ _ mF ⟨htl_le, hbp_le, vsF, hunF4, invF, hmF⟩)
  refine wp_join_group (ts := [i64, i64, .bool])
    (fun q2 m2 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R q2.1 q2.2.1 q2.2.2.1 m2) ?_ ?_
  · rintro _ ⟨tl2, bp2, tok2, ⟨⟩⟩ m2 ⟨htl2, hbp2, vs2, hun2, invG2, hmG2⟩; rw [Blocks.get_here]
    refine wp_join_group (ts := [i64])
      (fun q3 m3 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R q3.1 bp2 tok2 m3)
      (fun _ q3 m3 h3 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ _ m3 h3)) ?_
    intro _ hJt
    refine head_wp_jnz rfl (fun htok2 => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJt _ m2 ⟨htl2, hbp2, vs2, hun2, invG2, hmG2⟩)
    refine wr_jnz_ult rfl rfl (fun htl2_lt => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJt _ m2 ⟨htl2, hbp2, vs2, hun2, invG2, hmG2⟩)
    have hws_len : vs2.wsort.length = 2 * h0.max_vars.toNat := hmx1 ▸ invG2.lens .wsort (by decide)
    have htl_ws : tl2.toNat < vs2.wsort.length := hws_len.symm ▸ Nat.lt_of_lt_of_le htl2_lt hwcap
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wr_st_ws_at hwso1 rfl htl_ws hmG2 fun mW3 hmW3 => head_wp_add rfl rfl <|
      head_wp_jump rfl rfl ?_
    have htl3 : (tl2 + 1#64).toNat = tl2.toNat + 1 := wr_add1_lt htl2_lt
    exact hJt _ mW3 ⟨htl3 ▸ Nat.succ_le_of_lt htl2_lt,
      fun ht => htl3 ▸ Nat.le_succ_of_le (hbp2 ht),
      _, walk_run_hun_set (by decide) hun2, walk_run_loop_inv_ws invG2 List.length_set, hmW3⟩
  · intro _ hJs
    refine wr_jnz_uge rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJs _ mF ⟨htl_le, hbp_le, vsF, hunF4, invF, hmF⟩)
    refine wp_join_group (ts := [i64, i64, .bool])
      (fun q3 m3 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R q3.1 q3.2.1 q3.2.2.1 m3)
      (fun _ q3 m3 h3 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs _ m3 h3)) ?_
    intro Jf hJf
    have hfail : wp Γ Q X (.jump Jf (.imm 0#64, .imm 0#64, .imm false, ())) mF :=
      head_wp_jump rfl rfl <| hJf _ mF ⟨Nat.zero_le _, fun hc => Bool.noConfusion hc,
        vsF, hunF4, invF, hmF⟩
    refine wr_jnz_ugt rfl rfl (fun _ => wr_jnz_ule rfl rfl (fun hbp_tl => wr_jnz_ule rfl rfl
      (fun htl_lim => ?_) (fun _ => hfail)) (fun _ => hfail)) (fun _ => hfail)
    refine wp_while_state1 (t := i64) (α := BitVec 64) id (fun k => bp.toNat - k.toNat)
      (WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R bp.toNat)
      (fun _ hJK => head_wp_jump rfl rfl <| hJK 0#64 mF ⟨Nat.zero_le _, vsF, hunF4, invF, hmF⟩) ?_
    rintro _ k mK ⟨_, vsK, hunK, invK, hmK⟩ ihK; rw [Blocks.get_here]
    refine walk_run_flush_k1_body_wp hmx1 hwb1 hwso1 hcv_le0 hwcap hbp_tl htl_lim
      hunK invK hmK ihK ?_
    refine head_wp_sub rfl rfl ?_
    refine wp_while_state1 (t := i64) (α := BitVec 64) id (fun k2 => (tl - bp).toNat - k2.toNat)
      (WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R (tl - bp).toNat)
      (fun _ hJS => head_wp_jump rfl rfl <| hJS 0#64 mK ⟨Nat.zero_le _, vsK, hunK, invK, hmK⟩) ?_
    rintro _ k2 mS ⟨_, vsS, hunS, invS, hmS⟩ ihS; rw [Blocks.get_here]
    exact walk_run_flush_k2_body_wp hmx1 hwso1 hmx0 hwcap hbp_tl htl_lim hunS invS hmS ihS
      (hJf (tl - bp, 0#64, tok, ()) mS
        ⟨wr_sub64 hbp_tl ▸ Nat.le_trans (Nat.sub_le _ _) htl_lim,
         fun _ => Nat.zero_le _, vsS, hunS, invS, hmS⟩)

private theorem walk_run_post_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F_cur : List (List Nat)} {h0 hW hX1 : FullHdr} {vs0 vs4 vsF : ArrVals}
    {hp limit ulen' tl bp bu fl' ws' : BitVec 64} {fv : Val i32} {tok : Bool}
    {R : Mem 64 → Prop} {mF : Mem 64}
    {L : Cont [i64, i64, i64, i64, .bool, i64, i64]}
    (hcv1 : hX1.cur_vars = h0.cur_vars) (hmx1 : hX1.max_vars = h0.max_vars)
    (hwv1 : hX1.walk_vals = hW.walk_vals) (hwb1 : hX1.walk_best = hW.walk_best)
    (hwso1 : hX1.wsort = hW.wsort)
    (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hmx0 : h0.max_vars.toNat < 2 * dimacsBound)
    (hwcap : limit.toNat ≤ 2 * h0.max_vars.toNat)
    (htl_le : tl.toNat ≤ limit.toNat) (hbp_le : tok = true → bp.toNat ≤ tl.toNat)
    (hunF4 : ∀ a, a ∉ walkRunLoopArrs → vsF a = vs4 a)
    (invF : WalkRunInv F_cur h0 hW hX1 vs0 vs4 vsF)
    (hmF : WalkRunLoopMem hX1 hp vs4 vsF R mF)
    (hL_ret : ∀ (tl2 bp2 bu2 : BitVec 64) (tok2 : Bool) (m2 : Mem 64),
      WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R tl2 bp2 tok2 m2 →
      L (ulen', tl2, bp2, bu2, tok2, fl', ws', ()) m2) :
    wp Γ Q X (wrPostFlipAst h0 hW limit ulen' tl bp bu fl' ws' fv tok L) mF := by
  unfold wrPostFlipAst
  refine wp_join_group (ts := [i64, i64, .bool])
    (fun q1 m1 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R q1.1 q1.2.1 q1.2.2.1 m1) ?_
    (fun _ hJtl => walk_run_if_trail_ok_wp hmx1 hwb1 hwso1 hcv_le0 hmx0 hwcap
      htl_le hbp_le hunF4 invF hmF hJtl)
  rintro _ ⟨tl1, bp1, tok1, ⟨⟩⟩ m1 ⟨htl1, hbp1, vs1, hun1, invG, hm1⟩; rw [Blocks.get_here]
  refine wp_join_group (ts := [i64, i64, i64, .bool])
    (fun q2 m2 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R q2.1 q2.2.1 q2.2.2.2.1 m2)
    (fun _ ⟨tl2, bp2, bu2, tok2, ⟨⟩⟩ m2 h2 => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hL_ret tl2 bp2 bu2 tok2 m2 h2)) ?_
  intro _ hJb
  refine wr_jnz_ult rfl rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJb _ m1 ⟨htl1, hbp1, vs1, hun1, invG, hm1⟩)
  refine wp_join_group (ts := [i64, i64, .bool])
    (fun q3 m3 => WalkTlInv F_cur h0 hW hX1 vs0 vs4 limit hp R q3.1 q3.2.1 q3.2.2.1 m3)
    (fun _ q3 m3 h3 => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJb _ m3 h3)) ?_
  intro _ hJr
  refine head_wp_jnz rfl
    (fun _ => head_wp_jump rfl rfl <| hJr _ m1 ⟨htl1, fun _ => Nat.le_refl _, vs1, hun1, invG, hm1⟩)
    (fun _ => ?_)
  refine wp_while_state1 (t := i64) (α := BitVec 64) id (fun k => hX1.cur_vars.toNat - k.toNat)
    (WalkKInv F_cur h0 hW hX1 vs0 vs4 hp R hX1.cur_vars.toNat)
    (fun _ hJK => head_wp_jump rfl rfl <| hJK 0#64 m1 ⟨Nat.zero_le _, vs1, hun1, invG, hm1⟩) ?_
  rintro _ k mL ⟨_, vsL, hunL, invL, hmL⟩ ihK; rw [Blocks.get_here]
  exact walk_run_rebuild_best_body_wp hcv1 hmx1 hwv1 hwb1 hcv_le0 hmx0 hunL invL hmL ihK
    (hJr _ mL ⟨Nat.zero_le _, fun _ => Nat.le_refl _, vsL, hunL, invL, hmL⟩)

/-! ## 4. Public WP Soundness Theorem -/

public theorem kissat_walk_run_wp (Γ : Env)
    (hEd : Γ.Has "kissat_walk_enter_dense" walkEnterDenseSpec)
    (hWl : Γ.Has "kissat_watch_large_clauses" watchLargeWalkRunSpec)
    (hSp : Γ.Has "kissat_search_propagate" searchPropagateWalkRunSpec)
    (hInit : Γ.Has "kissat_walk_init_values" walkInitValuesSpec)
    (hCol : Γ.Has "kissat_walk_collect_clauses" walkCollectClausesSpec)
    (hCb : Γ.Has "kissat_walk_fit_cbval" walkFitCbvalSpec)
    (hConn : Γ.Has "kissat_walk_connect_occurrences" walkConnectOccsSpec)
    (hEff : Γ.Has "kissat_walk_effort" walkEffortSpec)
    (hPick : Γ.Has "kissat_walk_pick_literal" walkPickLiteralSpec)
    (hFlip : Γ.Has "kissat_walk_flip_literal" walkFlipLiteralSpec)
    (hSave : Γ.Has "kissat_walk_save_minimum" walkSaveMinSpec) :
    ∀ a m Q X, walkRunSpec a m Q X → Func.wp Γ kissat_walk_run_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, ext0, vs0, R, hg0, hbd0, hdel0, hlen0, hcw0, hwat0, hlm0, hnd0, hdm0, hcl0,
      hm0, hQ⟩
  have hmx_lt0 := hbd0.dense.max_vars_lt
  have hcv_le0 := hbd0.dense.cur_vars_le
  have hret0 := walk_run_ret0 hg0 hbd0 hlen0 hcw0 hwat0 hlm0 hnd0 hm0 hQ
  have hm0' : WalkRunMem h0 hp vs0 (array64 (hp - 2304#64) ext0 ⋆ R) m := by
    unfold WalkRunMem
    rw [sep_assoc (Eq (h0.At hp)), sep_comm (array64 (hp - 2304#64) ext0),
      ← sep_assoc (Eq (h0.At hp)), sep_assoc] at hm0
    exact hm0
  clear hm0
  dsimp only [Func.wp, kissat_walk_run_body, Prod.fst, Prod.snd]
  refine wr_ld_hdr_mem (by decide) h0.slice_cur_vars hm0' <|
    wr_ld_hdr_mem (by decide) h0.slice_max_vars hm0' <|
    wr_ld_hdr_mem (by decide) h0.slice_scratch_cap hm0' <|
    wr_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret0) fun hcv_ne =>
    wr_jnz_ugt rfl rfl (fun hgt => absurd hgt (Nat.not_lt_of_ge hcv_le0)) fun _ =>
    wr_ld_hdr_mem (by decide) h0.slice_fuel hm0' <|
    wr_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    wr_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ => ?_
  have hcv_pos : 0 < h0.cur_vars.toNat := wr_ne_zero_pos hcv_ne
  refine walk_run_call_enter_dense (hp := hp) hEd rfl hbd0 hlen0 hdm0 hcw0.watches hlm0 hm0'
    fun wlen1 wu1 nb1 oom1 vsR1 mR1 hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hwatR1 hnilR1 hmR1 => ?_
  let hR1 := walkEnterDenseHdr h0 wlen1 wu1 nb1 oom1
  refine wr_ld_hdr_mem (by decide) hR1.slice_oom hmR1 <|
    wr_jnz_ne rfl rfl (fun _ => head_wp_ret rfl <|
      walk_run_ret_enter_oom hg0 hcl0 hdm0 hcw0 hnd0 hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hwatR1
        hnilR1 hmR1 hQ) fun _ => ?_
  refine walk_run_call_init_vals (hp := hp) hInit rfl hbdR1 hlenR1 hmR1
    fun vs1 m1 hlen1 hun1 hm1 => ?_
  have harR1 : vsR1.arena = vs0.arena := hunR1 .arena (by decide)
  have har1 : vs1.arena = vs0.arena := (hun1 .arena (by decide)).trans harR1
  have hwv1 : vs1.watch_vec = vsR1.watch_vec := hun1 .watch_vec (by decide)
  have hws1 : vs1.watch_stk = vsR1.watch_stk := hun1 .watch_stk (by decide)
  refine wr_ld_hdr_mem (by decide) hR1.slice_num_binary hm1 <|
    wr_ld_hdr_mem (by decide) hR1.slice_num_irred hm1 <| head_wp_add rfl rfl ?_
  refine walk_run_call_collect (hp := hp) hCol rfl hbdR1 hlen1
    (har1 ▸ hcw0.arena) (har1 ▸ hwv1 ▸ hws1 ▸ harR1 ▸ hwatR1) (har1 ▸ hnd0) (har1 ▸ hcw0.srch_ok)
    hm1 fun ag2 ni2 vs2 rcol m2 hbdC hlenC hun2 hpm2 harC hwatC hndC hsrchC hm2 => ?_
  obtain ⟨hC, hC_def⟩ :
    ∃ x : FullHdr, x = (hR1.set_arena_garbage ag2).set_num_irred ni2 := ⟨_, rfl⟩
  have hpc : WalkRunPostCol F_cur h0 hC vs0 vs2 :=
    hC_def ▸ walk_run_post_col_mk hunR1 hvaR1 hlvR1 hlmR1 hun1 hun2 hpm2 harC
      hwatC hndC hsrchC hnilR1
  rw [← hC_def] at hbdC hlenC harC hwatC hndC hsrchC hm2; clear hC_def
  refine head_wp_sext rfl (by decide) <| head_wp_lshr_imm (va := rcol) (c := 32) rfl (by decide) <|
    head_wp_and rfl rfl ?_
  refine wp_join_group (ts := [i64]) (fun _ mJ => m2 = mJ) ?_
    (fun _ hJdiv => wr_jnz_ugt rfl rfl (fun _ => head_wp_jump rfl rfl (hJdiv _ m2 rfl))
      (fun _ => head_wp_jump rfl rfl (hJdiv _ m2 rfl)))
  rintro _ ⟨cl_div, ⟨⟩⟩ mJ rfl; rw [Blocks.get_here]
  refine wp_join_group (ts := [])
    (fun _ mE => ∃ vsE, ArrLensOk hC walkRunArrs vsE ∧ (∀ a, a ∉ [.scratch_buf] → vsE a = vs2 a) ∧
      WalkRunMem hC hp vsE (array64 (hp - 2304#64) ext0 ⋆ R) mE)
    (fun _ ⟨⟩ mE ⟨vsE, hlE, hsubE, hmE⟩ => by
      rw [Blocks.get_here]
      exact walk_run_leave_dense_early hWl hSp hg0 hdel0 hcl0 hdm0 hcw0 hbdC hpc hlE hsubE hmE hQ)
    ?_
  intro Je hJe
  have hje2 : wp Γ Q X (.jump Je ()) m2 :=
    head_wp_jump rfl rfl <| hJe () m2 ⟨vs2, hlenC, fun _ _ => rfl, hm2⟩
  refine wr_jnz_eq rfl rfl (fun _ => hje2) fun _ =>
    wr_jnz_ugt rfl rfl (fun _ => hje2) fun hncl_le =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wr_jnz_ugt rfl rfl (fun _ => hje2) fun hcap5_bv => ?_
  let ncl := rcol >>> (32 : Nat)
  have hncl_le' : ncl.toNat ≤ h0.scratch_cap.toNat := hncl_le
  have hsc64 : h0.scratch_cap.toNat < 2 ^ 64 :=
    Nat.lt_trans hbd0.scratch_cap_lt (by decide : dimacsBound < 2 ^ 64)
  have hcap5 : 2200 + 5 * ncl.toNat ≤ hC.scratch_cap.toNat := by
    have hmul : (5#64 * ncl).toNat = 5 * ncl.toNat := by
      rw [BitVec.toNat_mul, show (5#64 : BitVec 64).toNat = 5 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
          (Nat.lt_of_le_of_lt hncl_le' hbd0.scratch_cap_lt) (by decide)) (by decide))]
    have hadd : (2200#64 + 5#64 * ncl).toNat = 2200 + 5 * ncl.toNat := by
      rw [wr_add64, hmul]; rfl
      rw [hmul, show (2200#64 : BitVec 64).toNat = 2200 from rfl]
      exact Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_of_le_of_lt hncl_le' hbd0.scratch_cap_lt) (by decide)) 2200) (by decide)
    rw [show hC.scratch_cap = h0.scratch_cap from hpc.1 ▸ rfl]; exact hadd ▸ hcap5_bv
  refine walk_run_call_fit_cbval (hp := hp) hCb rfl hbdC hlenC hm2
    fun rcb vs3 m3 hlen3 hexps3 hun3 hm3 => ?_
  refine wr_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl <| hJe () m3 ⟨vs3, hlen3, hun3, hm3⟩)
    fun hrcb_ne => ?_
  refine walk_run_call_connect (hp := hp) hConn rfl hbdC hlen3 (hexps3 hrcb_ne) hm3
    fun init_u vs4 m4 _ hlen4 hexps4 hun4 hm4 => ?_
  have hkeep4 := walk_run_keep4_trans hun3 hun4
  refine walk_run_call_effort (hp := hp) hEff rfl hg0 hm4
    fun step_lim ext1 m5 hg1 _ hm5 => ?_
  refine head_wp_sext rfl (by decide) <|
    head_wp_lshr_imm (va := h0.cur_vars) (c := 2) rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := h0.cur_vars) (c := 1) rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wr_ld_hdr_mem (by decide) hC.slice_walk_vals hm5 <|
    wr_ld_hdr_mem (by decide) hC.slice_walk_best hm5 <|
    wr_ld_hdr_mem (by decide) hC.slice_scratch_buf hm5 <|
    wr_ld_hdr_mem (by decide) hC.slice_wsort hm5 ?_
  obtain ⟨R1, hR1_arr⟩ : ∃ P : Mem 64 → Prop, P = (array64 (hp - 2304#64) ext1 ⋆ R) := ⟨_, rfl⟩
  rw [← hR1_arr] at hm5
  have hm5L := walk_run_enter_loop hm5
  have inv0 := walk_run_init_inv_from_conn hbdC hpc hlen4 hexps4 hkeep4
  have hwcap : ((h0.cur_vars >>> (2 : Nat)) + 1#64).toNat ≤ 2 * h0.max_vars.toNat := by
    have hshr : (h0.cur_vars >>> (2 : Nat)).toNat = h0.cur_vars.toNat / 4 := wr_shr_toNat _ 2
    have hle : h0.cur_vars.toNat / 4 + 1 ≤ 2 * h0.max_vars.toNat :=
      Nat.two_mul h0.max_vars.toNat ▸
        Nat.add_le_add (Nat.le_trans (Nat.div_le_self _ _) hcv_le0) (Nat.le_trans hcv_pos hcv_le0)
    have hlt64 : (h0.cur_vars >>> (2 : Nat)).toNat + (1#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [hshr, show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact Nat.lt_of_le_of_lt hle (wr_2mv_lt64 hmx_lt0)
    rw [wr_add64 hlt64, hshr, show (1#64 : BitVec 64).toNat = 1 from rfl]
    exact hle
  let limit : BitVec 64 := (h0.cur_vars >>> (2 : Nat)) + 1#64
  have hunsat_n : (2200#64 + 4#64 * ncl).toNat = 2200 + 4 * ncl.toNat := by
    have h4 : (4#64 * ncl).toNat = 4 * ncl.toNat := by
      rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
          (Nat.lt_of_le_of_lt hncl_le' hbd0.scratch_cap_lt) (by decide)) (by decide))]
    rw [wr_add64, h4]; rfl
    rw [h4, show (2200#64 : BitVec 64).toNat = 2200 from rfl]
    exact Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt hncl_le' hbd0.scratch_cap_lt) (by decide)) 2200) (by decide)
  clear hEd hInit hCol hCb hConn hEff hret0 hlen0 hm0'
    hbdR1 hlenR1 hunR1 hvaR1 hlvR1 hlmR1 hwatR1 hnilR1 hmR1 hlen1 hun1 hm1
    harR1 har1 hwv1 hws1 hlenC hun2 hpm2 harC hwatC hndC hsrchC hm2 hrcb_ne hlen3 hexps3
    hun3 hm3 hlen4 hexps4 hun4 hm4 hkeep4 hm5 hje2 hJe hncl_le hncl_le'
  refine wp_while_break_state
    (β := Tup Val [i64, i64, i64, i64, .bool, i64, i64])
    (α := FullHdr × Tup Val [i64, i64, i64, i64, .bool, i64, i64])
    id (WalkBrkPost F_cur h0 hC vs0 vs4 hp R1)
    Prod.snd (fun st => st.1.fuel.toNat) (WalkLoopInv F_cur h0 hC vs0 vs4 limit hp R1)
    ?_ ?_ (fun _ _ _ hL => head_wp_jump rfl rfl <| hL (hC, init_u, 0#64, 0#64, init_u, true,
      0#64, 0#64, ()) m5 ⟨Nat.zero_le _, fun _ => Nat.le_refl _, vs4, fun _ _ => rfl, inv0, hm5L⟩)
  · rintro _ ⟨uc, tl, bp, bu, tok, fl, ws, ⟨⟩⟩ mX ⟨hX, vsX, hun4X, invX, hmX⟩; rw [Blocks.get_here]
    have hmX0 := walk_run_exit_loop (FullHdr.CfgEq.refl hX) hun4X hmX
    refine wp_join0 (fun mS => ∃ vsS, WalkRunInv F_cur h0 hC hX vs0 vs4 vsS ∧
        WalkRunMem hX hp vsS R1 mS)
      (fun _ mS ⟨vsS, invS, hmS⟩ => by
        rw [Blocks.get_here]; rw [hR1_arr] at hmS
        exact walk_run_leave_dense_inv hWl hSp hg1 hdel0 hcl0 hdm0 hcw0 hpc invS hmS hQ) ?_
    intro _ hJ
    refine wr_jnz_ult rfl rfl (fun _ =>
      walk_run_call_save_min (hp := hp) hSave rfl invX.bounds invX.lens hmX0
        fun vsS mS hlenS hunS hmS => head_wp_jump rfl rfl <|
          hJ mS ⟨vsS, walk_run_inv_save invX hlenS hunS, hmS⟩)
      (fun _ => head_wp_jump rfl rfl <| hJ mX ⟨vsX, invX, hmX0⟩)
  · rintro B L ⟨hX, uc, tl, bp, bu, tok, fl, ws, ⟨⟩⟩ mL hB hL
      ⟨htl_le, hbp_le, vsX, hunX, invX, hmX⟩
    clear hWl hSp hSave hg1 hdel0 hcl0 hdm0 hcw0 hbd0 hbdC hwat0 hlm0 hnd0 inv0 hm5L hQ
    rw [Blocks.get_here]; dsimp only [Prod.fst, Prod.snd] at htl_le hbp_le invX hmX hB hL ⊢
    have hbrk0 : wp Γ Q X (.jump B (.var uc, .var tl, .var bp, .var bu, .var tok, .var fl,
        .var ws, ())) mL :=
      head_wp_jump rfl rfl <| hB _ mL ⟨hX, vsX, hunX, invX, hmX⟩
    refine wr_jnz_ugt rfl rfl (fun huc_pos =>
      wr_jnz_ule rfl rfl (fun huc_le =>
        wr_jnz_ult rfl rfl (fun _ =>
          wr_ld_hdr_loop (by decide) hX.slice_fuel hmX <|
          wr_jnz_ugt rfl rfl (fun hfu_pos => ?_) (fun _ => hbrk0))
        (fun _ => hbrk0))
      (fun _ => hbrk0)) (fun _ => hbrk0)
    have huc_ne : uc ≠ 0#64 := wr_pos_ne_zero huc_pos
    have hfu1 : (hX.fuel - 1#64).toNat = hX.fuel.toNat - 1 := wr_sub1_toNat hfu_pos
    let hX1 := hX.set_fuel (hX.fuel - 1#64)
    have hfu_lt : hX1.fuel.toNat < hX.fuel.toNat := hfu1 ▸ Nat.sub_lt hfu_pos (by decide)
    have inv1 := walkRunInv_step_scratch invX (fl' := hX.fuel - 1#64) (Nat.le_of_lt hfu_lt)
      (Proofs.Dense.arrLensOk_congr_hdr (FullHdr.CfgEq.refl hX) invX.lens) invX.exps
      (fun _ _ => rfl)
    have hX_eq : hX = hC.set_fuel hX.fuel := invX.hdr_eq
    have hX1_eq : hX1 = hC.set_fuel (hX.fuel - 1#64) := by
      dsimp only [hX1]; rw [hX_eq]; rfl
    have hscrX : hX.scratch_buf = hC.scratch_buf := hX_eq ▸ rfl
    have hcv1 : hX1.cur_vars = h0.cur_vars := (hX1_eq ▸ rfl : hX1.cur_vars = hC.cur_vars).trans
      (hpc.1 ▸ rfl)
    have hmx1 : hX1.max_vars = h0.max_vars := (hX1_eq ▸ rfl : hX1.max_vars = hC.max_vars).trans
      (hpc.1 ▸ rfl)
    have hwv1 : hX1.walk_vals = hC.walk_vals := hX1_eq ▸ rfl
    have hwb1 : hX1.walk_best = hC.walk_best := hX1_eq ▸ rfl
    have hwso1 : hX1.wsort = hC.wsort := hX1_eq ▸ rfl
    have hle2200 : 2200 ≤ vsX.scratch_buf.length := by
      have hlen_s : vsX.scratch_buf.length = hX.scratch_cap.toNat :=
        invX.lens .scratch_buf (by decide)
      have hsc_eq : hX.scratch_cap = hC.scratch_cap := hX_eq ▸ rfl
      rw [hlen_s, hsc_eq]; exact Nat.le_trans (Nat.le_add_right 2200 _) hcap5
    refine wr_ld_hdr_loop (by decide) hX.slice_fuel hmX <| head_wp_sub rfl rfl <|
      wr_st_fuel_loop hmX fun m1 hm1 => head_wp_add rfl rfl <|
      wr_ld_hdr_loop (by decide) hX1.slice_scratch_buf hm1 <|
      wr_tbl1083_ld hle2200 hm1 fun cnt _ =>
      head_wp_urem rfl rfl huc_ne <|
      wr_tbl1083_st hle2200 invX.exps hm1 fun scr' m2 hlen_scr' hexp' hm2 => ?_
    let vsX' := { vsX with scratch_buf := scr' }
    have hvsX'_eq : vsX' = vsX.set .scratch_buf scr' := rfl
    have hunX' : ∀ a, a ∉ walkRunLoopArrs → vsX' a = vs4 a :=
      hvsX'_eq.symm ▸ walk_run_hun_set (by decide) hunX
    have inv1' := walk_run_inv_set_scr inv1 hlen_scr' hexp'
    rw [← hvsX'_eq] at inv1'
    have hidx_lt : 2200 + 4 * ncl.toNat + (cnt % uc).toNat < vsX'.scratch_buf.length :=
      walk_run_scr_idx_lt cnt inv1'.hdr_eq inv1'.lens huc_pos huc_le hcap5
    have hidx_n : (2200#64 + 4#64 * ncl + cnt % uc).toNat =
        2200 + 4 * ncl.toNat + (cnt % uc).toNat := by
      have hlen_c : vsX'.scratch_buf.length = h0.scratch_cap.toNat := by
        have h1 : vsX'.scratch_buf.length = hX1.scratch_cap.toNat :=
          inv1'.lens .scratch_buf (by decide)
        rw [h1, show hX1.scratch_cap = hC.scratch_cap from hX1_eq ▸ rfl,
          show hC.scratch_cap = h0.scratch_cap from hpc.1 ▸ rfl]
      rw [wr_add64 (hunsat_n.symm ▸ Nat.lt_trans (hlen_c ▸ hidx_lt) hsc64), hunsat_n]
    refine head_wp_add rfl rfl <|
      wr_ld_scr_loop (hX1_eq ▸ rfl : hX1.scratch_buf = hC.scratch_buf) hidx_n hidx_lt hm2 <|
      head_wp_zext rfl (by decide) <| wr_jnz_uge rfl rfl
        (fun _ => head_wp_jump rfl rfl <| hB _ m2 ⟨hX1, vsX', hunX', inv1', hm2⟩) fun _ => ?_
    have hcfg1 := FullHdr.CfgEq.refl hX1
    refine walk_run_call_pick (hp := hp) hPick rfl hcfg1 inv1'.bounds inv1'.lens inv1'.exps
      hunX' hm2 fun rpk vsP mP hlenP hexpP hunP hunP4 hmP => ?_
    have invP := walk_run_inv_pick inv1' hlenP hexpP hunP
    refine head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_lshr_imm (va := rpk) (c := 32) rfl (by decide) <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
      wr_jnz_uge rfl rfl
        (fun _ => head_wp_jump rfl rfl <| hL (hX1, uc, tl, bp, bu, tok, fl + 1#64,
          ws + (rpk >>> (32 : Nat)), ()) mP hfu_lt ⟨htl_le, hbp_le, vsP, hunP4, invP, hmP⟩)
        fun _ => ?_
    refine walk_run_call_flip (hp := hp) hFlip rfl hcfg1 invP.bounds invP.lens invP.exps hunP4 hmP
      fun rflp vsF mF _ hlenF hexpF hunF hunF4 hmF => ?_
    have invF := walk_run_inv_flip invP hlenF hexpF hunF
    refine head_wp_and rfl rfl <| head_wp_sext rfl (by decide) <|
      head_wp_lshr_imm (va := rflp) (c := 32) rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_lshr_imm (c := 1) rfl (by decide) ?_
    exact walk_run_post_flip_wp hcv1 hmx1 hwv1 hwb1 hwso1 hcv_le0 hmx_lt0 hwcap
      htl_le hbp_le hunF4 invF hmF
      fun tl2 bp2 bu2 tok2 m2 ⟨htl2, hbp2, vs2, hun2, invJ, hmJ⟩ =>
        hL (hX1, rflp &&& 0xFFFFFFFF#64, tl2, bp2, bu2, tok2, fl + 1#64,
          ws + (rpk >>> (32 : Nat)) + (rflp >>> (32 : Nat)), ()) m2 hfu_lt
          ⟨htl2, hbp2, vs2, hun2, invJ, hmJ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Walk
