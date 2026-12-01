/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ana
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
import LeanQbe.T.Logic.Arith

/-!
# Conflict-Analysis Helpers & Memory View for `kitten_analyze` (`Proofs.Kitten.K2Analyze`)

Pure invariant, resolvent, backtracking, learned-clause, `kittenTailEq`, header-update,
pointer-arithmetic, and `K2AnalyzeMem` helpers supporting `kitten_analyze_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. `kitten_analyze` Slab View, Pointer & Header Helpers -/

private theorem k2_pull1 {A0 A1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ R)) = (A1 ⋆ (A0 ⋆ R)) := by
  rw [← sep_assoc, sep_comm A0 A1, sep_assoc]

private theorem k2_pull2 {A0 A1 A2 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A2 ⋆ (A0 ⋆ (A1 ⋆ R))) := by
  rw [k2_pull1 (A0 := A1), k2_pull1]

private theorem k2_pull3 {A0 A1 A2 A3 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) = (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
  rw [k2_pull2 (A0 := A1), k2_pull1]

private theorem k2_pull4 {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  rw [k2_pull3 (A0 := A1), k2_pull1]

private theorem k2_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k2_pull4 (A0 := A1), k2_pull1]

private theorem k2_pull6 {A0 A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R))))))) =
      (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R))))))) := by
  rw [k2_pull5 (A0 := A1), k2_pull1]

private theorem k2_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k2_pull6 (A0 := A1), k2_pull1]

private theorem k2_pull7_end {A0 A1 A2 A3 A4 A5 A6 A7 : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ A7))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ A6))))))) := by
  rw [sep_comm A6 A7]; exact k2_pull6 (R := A6)

@[expose] public def kittenAnalyzeRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit)

public theorem kittenMem_eq_analyze (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenMem E kPtr ks =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
       array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
       kittenAnalyzeRest E kPtr ks) := by
  unfold kittenMem kittenAnalyzeRest; simp only [sep_assoc]
  congr 1; congr 1; congr 1
  rw [k2_pull3]; congr 1
  rw [k2_pull3]; congr 1
  rw [k2_pull3]; congr 1
  rw [k2_pull3]; congr 1
  rw [k2_pull7]; congr 1
  rw [k2_pull7]; congr 1
  rw [k2_pull7_end]

@[reducible, expose] public def K2AnalyzeMem (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                      (kittenAnalyzeRest E kPtr ks ⋆ R))))))))))

public theorem kittenMem_to_k2Analyze {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (kittenMem E kPtr ks ⋆ R) m) :
    K2AnalyzeMem E kPtr ks R m := by
  rw [kittenMem_eq_analyze] at hm
  simpa only [K2AnalyzeMem, sep_assoc] using hm

public theorem k2Analyze_to_kittenMem {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : K2AnalyzeMem E kPtr ks R m) :
    (kittenMem E kPtr ks ⋆ R) m := by
  rw [kittenMem_eq_analyze]
  simpa only [K2AnalyzeMem, sep_assoc] using hm

public theorem k2a_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat)) + (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hmv := kittenSub_mv32_toNat hE
  have hmc := kittenSub_mc32_toNat hE
  have h12 : ((12 : BitVec 32) * E.mv32).toNat = 12 * E.effV := by
    change (BitVec.ofNat 32 12 * E.mv32).toNat = 12 * E.effV
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmv]
    rw [Nat.mod_eq_of_lt (by omega : 12 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 12 * E.effV < 2 ^ 32)]
  have hs1 : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [k1_bv32_lshr_1, hmv]
  have hs2 : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmc]; omega
  have hov : E.oClOff = 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl := by
    simp only [KittenSub.oClOff, KittenSub.oWLink]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add,
    h12, hs1, hs2]
  rw [show (32 : BitVec 32).toNat = 32 from rfl, show (4 : BitVec 64).toNat = 4 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (32 + 12 * E.effV + E.effV / 2 + 4 * E.maxCl) * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by rw [hov]; omega : 4 * E.oClOff < 2 ^ 64)]
  rw [hov]; omega

public theorem k2a_hdr_set_init (ks : KittenState) :
    (((kittenHdrWords ks).set (64 / 4) 1#32).set (68 / 4) 0#32).set (80 / 4) 0#32 =
      kittenHdrWords { ks with nkl := 1#32, nana := 0#32, openCnt := 0#32 } := rfl

public theorem k2a_hdr_set_open (ks : KittenState) (op : BitVec 32) :
    (kittenHdrWords ks).set (80 / 4) op = kittenHdrWords { ks with openCnt := op } := rfl

public theorem k2a_hdr_set_alen (ks : KittenState) (al : BitVec 32) :
    (kittenHdrWords ks).set (52 / 4) al = kittenHdrWords { ks with alen := al } := rfl

public theorem k2a_hdr_set_nc (ks : KittenState) (nc' : BitVec 32) :
    (kittenHdrWords ks).set (4 / 4) nc' = kittenHdrWords { ks with nc := nc' } := rfl

/-! ## 2. Pure Conflict-Analysis Invariant & Resolvent Helpers -/

public theorem k2a_init_anaInv {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hlvl_pos : 0 < ks.lvl.toNat)
    (hvdec : ∃ v < ks.nv.toNat, ks.lvlArr[v]?.getD 0#32 = ks.lvl) :
    let ks0 : KittenState := { ks with nkl := 1#32, nana := 0#32, openCnt := 0#32 }
    KittenAnaInv E P ks0 ks.trl_end.toNat ∧ KittenAnaPreserved ks ks0 ∧
      kittenTailEq E.cap ks ks0 := by
  intro ks0
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh0 : ks0.ShapesOk E := { hsh with }
  have hnv_pos : 1 ≤ ks.nv.toNat := by obtain ⟨v, hv, _⟩ := hvdec; omega
  have hfl_clean := hcl.flags_clean
  have hfilt0 : ((List.range ks.trl_end.toNat).filter fun j =>
      let v := (ks0.trl[j]?.getD 0#32).toNat / 2
      decide (ks0.lvlArr[v]?.getD 0#32 = ks0.lvl ∧
        (ks0.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)) = [] := by
    rw [List.filter_eq_nil_iff]; intro j hj; rw [List.mem_range] at hj
    have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
      rw [hsh.trl_len]; have := hinv.assign.trl_end_le; have := hcl.nv_le; omega
    have hlt := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hj htrl_len)
    simp only [decide_eq_true_eq]; intro h
    exact h.2 (hfl_clean _ (by change (ks.trl[j]?.getD 0#32).toNat / 2 < ks.nv.toNat; omega))
  refine ⟨⟨hsh0, hcl.acap_eq, hcl.max_v_eq, hcl.max_orig_eq,
    hcl.max_cl_eq, hcl.nv_le, hcl.nc_le, hcl.alen_le,
    hcl.nassump_le, hlvl_pos, Nat.le_refl _, hcl.cl_wf, hcl.cl_mono,
    hcl.incons_ok, hcl.assump_ok, hinv.watches,
    kittenBaseAssignOk_cast hinv.assign, hsync, hinv.reasons,
    by change 1 ≤ (1#32 : BitVec 32).toNat; decide, by change 1 ≤ ks.nv.toNat; exact hnv_pos,
    by change (0#32 : BitVec 32).toNat ≤ ks.nv.toNat; simp,
    by change ((ks.ana.take 0).map BitVec.toNat).Nodup; simp,
    fun i hi => by change i < (0#32 : BitVec 32).toNat at hi; simp at hi,
    fun v hv => ⟨fun h => absurd (hfl_clean v hv) h,
      fun ⟨_, hi, _⟩ => by change _ < (0#32 : BitVec 32).toNat at hi; simp at hi⟩,
    fun i hi1 hi2 => by change i < (1#32 : BitVec 32).toNat at hi2; simp at hi2; omega,
    fun v hv hnz _ => absurd (hfl_clean v hv) hnz,
    fun v hv hnz => absurd (hfl_clean v hv) hnz,
    by change (((ks.kl.take 1).drop 1).map _).Nodup
       have : (ks.kl.take 1).drop 1 = [] := List.drop_eq_nil_of_le (by simp; omega)
       rw [this]; simp,
    by rw [hfilt0]; rfl, fun v hv hnz _ => absurd (hfl_clean v hv) hnz⟩,
    kittenAnaPreserved_frame ks, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

public theorem k2a_resolvent_step_skip {E : KittenSub} {P : (Nat → Bool) → Prop}
    {st : KittenState} {idx' : Nat} (hinv : KittenAnaInv E P st (idx' + 1))
    (hskip : ¬ ((st.flags[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      st.lvlArr[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 = st.lvl)) :
    KittenAnaInv E P st idx' ∧
      kittenResolventLits st (idx' + 1) = kittenResolventLits st idx' := by
  have hdec_f : decide (st.lvlArr[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 = st.lvl ∧
      (st.flags[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) = false :=
    decide_eq_false fun h => hskip ⟨h.2, h.1⟩
  have hop_eq : st.openCnt.toNat = ((List.range idx').filter fun j =>
      let v := (st.trl[j]?.getD 0#32).toNat / 2
      decide (st.lvlArr[v]?.getD 0#32 = st.lvl ∧
        (st.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)).length := by
    have h := hinv.open_eq; rw [List.range_succ, List.filter_append, List.filter_cons] at h
    simpa only [hdec_f, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil] using h
  refine ⟨⟨hinv.shapes, hinv.acap_eq, hinv.max_v_eq, hinv.max_orig_eq, hinv.max_cl_eq,
    hinv.nv_le, hinv.nc_le, hinv.alen_le, hinv.nassump_le, hinv.lvl_pos,
    by have := hinv.idx_le; omega, hinv.cl_wf, hinv.cl_mono, hinv.incons_ok, hinv.assump_ok,
    hinv.watches, hinv.assign, hinv.synced, hinv.reasons, hinv.nkl_pos, hinv.nkl_le, hinv.nana_le,
    hinv.ana_nodup, hinv.ana_lt, hinv.flags_seen, hinv.kl_nonTop, hinv.kl_injective, hinv.nkl_count,
    hinv.kl_nodup, hop_eq, hinv.seen_in_trl⟩, ?_⟩
  unfold kittenResolventLits; rw [List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  have hno : ¬ (st.lvlArr[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 = st.lvl ∧
      (st.flags[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) :=
    fun h => hskip ⟨h.2, h.1⟩
  simp [hno]

public theorem k2a_resolvent_step_hit {E : KittenSub} {P : (Nat → Bool) → Prop}
    {st : KittenState} {idx' : Nat} (hinv : KittenAnaInv E P st (idx' + 1))
    (hhit : (st.flags[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      st.lvlArr[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 = st.lvl) :
    let p := st.trl[idx']?.getD 0#32
    let st1 : KittenState := { st with openCnt := st.openCnt - 1#32 }
    0 < st.openCnt.toNat ∧ KittenAnaInv E P st1 idx' ∧ KittenAnaPreserved st st1 ∧
    kittenTailEq E.cap st st1 ∧
    ∀ x ∈ kittenResolventLits st (idx' + 1),
      x ∈ (p.toNat ^^^ 1) :: kittenResolventLits st1 idx' := by
  intro p st1
  have hdec_t : decide (st.lvlArr[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 = st.lvl ∧
      (st.flags[(st.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) = true :=
    decide_eq_true ⟨hhit.2, hhit.1⟩
  have hop_succ : st.openCnt.toNat = ((List.range idx').filter fun j =>
      let v := (st.trl[j]?.getD 0#32).toNat / 2
      decide (st.lvlArr[v]?.getD 0#32 = st.lvl ∧
        (st.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)).length + 1 := by
    have h := hinv.open_eq; rw [List.range_succ, List.filter_append, List.filter_cons] at h
    simpa only [hdec_t, ↓reduceIte, List.filter_nil, List.length_append, List.length_singleton]
      using h
  have hpos : 0 < st.openCnt.toNat := by omega
  have hsub : (st.openCnt - 1#32).toNat = st.openCnt.toNat - 1 := by bv_omega
  have hsh1 : st1.ShapesOk E := { hinv.shapes with }
  have hinv1 : KittenAnaInv E P st1 idx' :=
    ⟨hsh1, hinv.acap_eq, hinv.max_v_eq, hinv.max_orig_eq, hinv.max_cl_eq, hinv.nv_le, hinv.nc_le,
     hinv.alen_le, hinv.nassump_le, hinv.lvl_pos,
     by change idx' ≤ st.trl_end.toNat; have := hinv.idx_le; omega,
     hinv.cl_wf, hinv.cl_mono, hinv.incons_ok, hinv.assump_ok, hinv.watches,
     kittenBaseAssignOk_cast hinv.assign, hinv.synced,
     hinv.reasons, hinv.nkl_pos, hinv.nkl_le, hinv.nana_le, hinv.ana_nodup, hinv.ana_lt,
     hinv.flags_seen, hinv.kl_nonTop, hinv.kl_injective, hinv.nkl_count, hinv.kl_nodup,
     by change (st.openCnt - 1#32).toNat = ((List.range idx').filter fun j =>
          let v := (st.trl[j]?.getD 0#32).toNat / 2
          decide (st.lvlArr[v]?.getD 0#32 = st.lvl ∧
            (st.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)).length
        rw [hsub, hop_succ]; omega,
     hinv.seen_in_trl⟩
  refine ⟨hpos, hinv1, kittenAnaPreserved_frame st,
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun x hx => ?_⟩
  rw [k1a_mem_resolvent_iff] at hx; rw [List.mem_cons, k1a_mem_resolvent_iff]
  rcases hx with ⟨j, hj, htrl, hlvl, hfl⟩ | hr
  · by_cases hji : j = idx'
    · left; subst hji; have hx_eq : p.toNat = x ^^^ 1 := htrl; rw [hx_eq, k1_nat_xor1_xor1]
    · right; left; exact ⟨j, by omega, htrl, hlvl, hfl⟩
  · right; right; exact hr

public theorem k2a_uip_exit {E : KittenSub} {P : (Nat → Bool) → Prop} {st1 : KittenState}
    {idx' : Nat} (hinv : KittenAnaInv E P st1 idx') (hop0 : st1.openCnt = 0#32) :
    kittenResolventLits st1 idx' = ((st1.kl.take st1.nkl.toNat).drop 1).map BitVec.toNat := by
  have hfilt_nil : ((List.range idx').filter fun j =>
      let v := (st1.trl[j]?.getD 0#32).toNat / 2
      decide (st1.lvlArr[v]?.getD 0#32 = st1.lvl ∧
        (st1.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)) = [] := by
    have h := hinv.open_eq; rw [hop0] at h
    exact List.eq_nil_of_length_eq_zero (by simpa using h.symm)
  have hno : ∀ j < idx',
      ¬ (st1.lvlArr[(st1.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 = st1.lvl ∧
         (st1.flags[(st1.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) := by
    intro j hj hc
    have hmem : j ∈ ((List.range idx').filter fun j =>
        let v := (st1.trl[j]?.getD 0#32).toNat / 2
        decide (st1.lvlArr[v]?.getD 0#32 = st1.lvl ∧
          (st1.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hc⟩
    rw [hfilt_nil] at hmem; cases hmem
  unfold kittenResolventLits
  have hfm : ((List.range idx').filterMap fun j =>
      let l := (st1.trl[j]?.getD 0#32).toNat
      if st1.lvlArr[l / 2]?.getD 0#32 = st1.lvl ∧ (st1.flags[l / 2]?.getD 0#32 &&& 2#32) ≠ 0#32
      then some (l ^^^ 1) else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro j hj; rw [List.mem_range] at hj; dsimp only; rw [k1a_ite_f (hno j hj)]
  rw [hfm, List.nil_append]

public theorem k2a_rsn_pre {E : KittenSub} {P : (Nat → Bool) → Prop} {st1 : KittenState}
    {idx' : Nat} (hinv : KittenAnaInv E P st1 idx') (hidx' : idx' < st1.trl_end.toNat)
    (hpos : 0 < st1.openCnt.toNat)
    (hlvl_p : st1.lvlArr[(st1.trl[idx']?.getD 0#32).toNat / 2]?.getD 0#32 = st1.lvl) :
    let p := st1.trl[idx']?.getD 0#32; let pv := p >>> 1
    let rsn := st1.rsn[pv.toNat]?.getD 0#32
    p.toNat < 2 * st1.nv.toNat ∧ pv.toNat = p.toNat / 2 ∧ pv.toNat < st1.nv.toNat ∧
    rsn ≠ 0xFFFFFFFF#32 ∧ rsn.toNat < st1.nc.toNat ∧
    p.toNat ∈ kittenClauseLits st1 rsn.toNat ∧
    (∀ l ∈ kittenClauseLits st1 rsn.toNat, l / 2 = pv.toNat → l = p.toNat) ∧
    (∀ l ∈ kittenClauseLits st1 rsn.toNat, l / 2 ≠ pv.toNat →
      st1.vals[l]? = some 2#8 ∧ ∃ j < idx', (st1.trl[j]?.getD 0#32).toNat = l ^^^ 1) := by
  intro p pv rsn
  have htrl_len : st1.trl_end.toNat ≤ st1.trl.length := by
    rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; have := hinv.nv_le; omega
  have hp_lt : p.toNat < 2 * st1.nv.toNat :=
    hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hidx' htrl_len)
  obtain ⟨hpv_eq, hpv_lt⟩ := k1_bv32_div2_lt hp_lt
  have hrl : p.toNat / 2 < st1.rsn.length := by
    rw [hinv.shapes.rsn_len]; have := hinv.nv_le; omega
  have hfilt_ne : ((List.range idx').filter fun j =>
      let v := (st1.trl[j]?.getD 0#32).toNat / 2
      decide (st1.lvlArr[v]?.getD 0#32 = st1.lvl ∧
        (st1.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)) ≠ [] := by
    intro hnil; have h := hinv.open_eq; rw [hnil] at h; simp at h; omega
  obtain ⟨j0, hj0_mem⟩ := List.exists_mem_of_ne_nil _ hfilt_ne
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj0_mem
  have hrsn_ne : rsn ≠ 0xFFFFFFFF#32 := by
    have hd := hinv.assign.dec_earliest idx' j0 hj0_mem.1 hidx'
      (by rw [hlvl_p]; exact hinv.lvl_pos) (hj0_mem.2.1.trans hlvl_p.symm)
    dsimp only [rsn]; rw [hpv_eq, List.getElem?_eq_getElem hrl, Option.getD_some]
    simpa only [p, List.getElem?_eq_getElem hrl, Option.getD_some] using hd
  have hro := hinv.reasons idx' hidx'; dsimp only at hro
  have hrsn_eq : st1.rsn[p.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
    dsimp only [rsn, pv]; rw [hpv_eq]
    simp only [List.getElem?_eq_getElem hrl, Option.getD_some]
  rw [hrsn_eq] at hro
  rcases hro with hff | ⟨hr_lt, hp_mem, hall⟩
  · exact absurd hff hrsn_ne
  · refine ⟨hp_lt, hpv_eq, hpv_lt, hrsn_ne, hr_lt, hp_mem, ?_, ?_⟩
    · intro l hl hlv; by_cases hlp : l = p.toNat
      · exact hlp
      · exfalso; obtain ⟨j, hj, hjeq⟩ := hall l hl hlp
        have hvar : (st1.trl[j]?.getD 0#32).toNat / 2 = p.toNat / 2 := by
          rw [hjeq, k1a_xor1_div2, hlv, hpv_eq]
        exact kitten_trl_nodup_var_ne hinv.shapes hinv.nv_le hinv.assign
          (Nat.lt_trans hj hidx') hidx' (by omega) hvar
    · intro l hl hne
      have hlp : l ≠ p.toNat := fun heq => hne (by rw [heq, hpv_eq])
      obtain ⟨j, hj, hjeq⟩ := hall l hl hlp
      have hsy := hinv.synced j (Nat.lt_trans hj hidx'); dsimp only at hsy
      rw [hjeq, k1_nat_xor1_xor1] at hsy; exact ⟨hsy.2, j, hj, hjeq⟩

/-! ## 3. Pure Learned-Clause Swap, Backtracking, & Assignment Helpers -/

public theorem k2a_swap_kl_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {stClean : KittenState} {uip wi jlvl : BitVec 32} (hE : E.Valid)
    (hinv : KittenInv E.cap P stClean) (hmv : stClean.max_v = E.mv32)
    (hsync : KittenTrailSynced stClean)
    (hnkl_pos : 1 ≤ stClean.nkl.toNat) (hnkl_le : stClean.nkl.toNat ≤ stClean.nv.toNat)
    (hwi : 2 ≤ stClean.nkl.toNat → 1 ≤ wi.toNat ∧ wi.toNat < stClean.nkl.toNat)
    (hkl_nt : ∀ k, 1 ≤ k → k < stClean.nkl.toNat →
      let l := (stClean.kl[k]?.getD 0#32).toNat
      l < 2 * stClean.nv.toNat ∧ 0 < (stClean.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (stClean.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧ stClean.vals[l]? = some 2#8) :
    let stKl0 : KittenState := { stClean with kl := stClean.kl.set 0 uip }
    let stSw : KittenState :=
      if 2 ≤ stClean.nkl.toNat ∧ wi ≠ 1#32 then
        { stKl0 with
          kl := (stKl0.kl.set 1 (stKl0.kl[wi.toNat]?.getD 0#32)).set wi.toNat
            (stKl0.kl[1]?.getD 0#32) }
      else stKl0
    KittenInv E.cap P stSw ∧ KittenTrailSynced stSw ∧ KittenAnaPreserved stClean stSw ∧
    kittenTailEq E.cap stClean stSw ∧
    stSw.nkl = stClean.nkl ∧ stSw.nana = stClean.nana ∧ stSw.ana = stClean.ana ∧
    stSw.kl[0]? = some uip ∧
    (∀ x ∈ uip.toNat :: ((stClean.kl.take stClean.nkl.toNat).drop 1).map BitVec.toNat,
      x ∈ (stSw.kl.take stClean.nkl.toNat).map BitVec.toNat) ∧
    (∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ 0 < (stSw.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧ stSw.vals[l]? = some 2#8) := by
  intro stKl0 stSw
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le; have hkl_len : stClean.kl.length = E.effV := hsh.kl_len
  have hsh0 : stKl0.ShapesOk E := { hsh with kl_len := by simp [stKl0, hkl_len] }
  have hshSw : stSw.ShapesOk E := by
    dsimp only [stSw]; by_cases hc : 2 ≤ stClean.nkl.toNat ∧ wi ≠ 1#32
    · rw [k1a_ite_t hc]; exact { hsh0 with kl_len := by simp [hsh0.kl_len] }
    · rw [k1a_ite_f hc]; exact hsh0
  have hfr : ∃ kl', stSw = { stClean with kl := kl' } := by
    dsimp only [stSw, stKl0]; by_cases hc : 2 ≤ stClean.nkl.toNat ∧ wi ≠ 1#32
    · rw [k1a_ite_t hc]; exact ⟨_, rfl⟩
    · rw [k1a_ite_f hc]; exact ⟨_, rfl⟩
  obtain ⟨kl', hfr_eq⟩ := hfr
  have hpres : KittenAnaPreserved stClean stSw := by rw [hfr_eq]; exact kittenAnaPreserved_frame _
  have htlSw : kittenTailEq E.cap stClean stSw := by
    rw [hfr_eq]; exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have ⟨hinvSw, hsyncSw⟩ := k1a_inv_of_ana_clean hE hinv hmv hsync hshSw hpres
    (by rw [hfr_eq]; exact hcl.nkl_le) (by rw [hfr_eq]; exact hcl.nana_le)
    (by rw [hfr_eq]; exact hcl.flags_clean)
  have hkl0_0 : stKl0.kl[0]? = some uip := List.getElem?_set_self (by omega)
  have hkl0_pos : ∀ k, 1 ≤ k → stKl0.kl[k]? = stClean.kl[k]? := fun k hk =>
    List.getElem?_set_ne (by omega)
  have hsw_nkl : stSw.nkl = stClean.nkl := by rw [hfr_eq]
  have hsw0 : stSw.kl[0]? = some uip := by
    dsimp only [stSw]; by_cases hc : 2 ≤ stClean.nkl.toNat ∧ wi ≠ 1#32
    · rw [k1a_ite_t hc]; have ⟨hw1, _⟩ := hwi hc.1
      dsimp only
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hkl0_0
    · rw [k1a_ite_f hc]; exact hkl0_0
  have hmem_of_idx : ∀ k < stClean.nkl.toNat,
      (stSw.kl[k]?.getD 0#32).toNat ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat := by
    intro k hk; have hk_len : k < stSw.kl.length := by rw [hshSw.kl_len]; omega
    rw [List.mem_map]; refine ⟨stSw.kl[k]'hk_len, ?_, by simp [List.getElem?_eq_getElem hk_len]⟩
    rw [List.mem_take_iff_getElem]; exact ⟨k, by rw [hsw_nkl]; omega, rfl⟩
  have hbij : ∀ k, 1 ≤ k → k < stClean.nkl.toNat →
      ∃ k', 1 ≤ k' ∧ k' < stClean.nkl.toNat ∧ stSw.kl[k]? = stClean.kl[k']? := by
    intro k hk1 hk_lt; by_cases hc : 2 ≤ stClean.nkl.toNat ∧ wi ≠ 1#32
    · obtain ⟨hw1, hw_lt⟩ := hwi hc.1
      have hkl_sw : stSw.kl = (stKl0.kl.set 1 (stKl0.kl[wi.toNat]?.getD 0#32)).set wi.toNat
          (stKl0.kl[1]?.getD 0#32) := by dsimp only [stSw]; rw [k1a_ite_t hc]
      by_cases hkw : k = wi.toNat
      · subst hkw; refine ⟨1, by omega, by omega, ?_⟩
        rw [hkl_sw, List.getElem?_set_self (by rw [List.length_set, hsh0.kl_len]; omega),
          hkl0_pos 1 (by omega), List.getElem?_eq_getElem (by omega : 1 < stClean.kl.length),
          Option.getD_some]
      · by_cases hk_1 : k = 1
        · subst hk_1; refine ⟨wi.toNat, hw1, hw_lt, ?_⟩
          rw [hkl_sw, List.getElem?_set_ne (by omega),
            List.getElem?_set_self (by rw [hsh0.kl_len]; omega), hkl0_pos wi.toNat hw1,
            List.getElem?_eq_getElem (by omega : wi.toNat < stClean.kl.length), Option.getD_some]
        · refine ⟨k, hk1, hk_lt, ?_⟩
          rw [hkl_sw, List.getElem?_set_ne (Ne.symm hkw), List.getElem?_set_ne (Ne.symm hk_1),
            hkl0_pos k hk1]
    · refine ⟨k, hk1, hk_lt, ?_⟩
      have hkl_sw : stSw.kl = stKl0.kl := by dsimp only [stSw]; rw [k1a_ite_f hc]
      rw [hkl_sw, hkl0_pos k hk1]
  refine ⟨hinvSw, hsyncSw, hpres, htlSw, hsw_nkl, by rw [hfr_eq], by rw [hfr_eq], hsw0, ?_, ?_⟩
  · intro x hx; rw [← hsw_nkl]; rcases List.mem_cons.mp hx with rfl | hx_tl
    · have h0 := hmem_of_idx 0 (by omega); rwa [hsw0, Option.getD_some] at h0
    · rw [List.mem_map] at hx_tl; obtain ⟨b, hb, rfl⟩ := hx_tl
      rw [List.mem_iff_getElem] at hb; obtain ⟨k, hk, rfl⟩ := hb
      have hk1 : k + 1 < stClean.nkl.toNat := by simp [List.length_take, hkl_len] at hk; omega
      have hb_eq : (((stClean.kl.take stClean.nkl.toNat).drop 1)[k]'hk) =
          stClean.kl[k + 1]?.getD 0#32 := by
        simp only [List.getElem_drop, List.getElem_take]
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1; omega
      rw [hb_eq]
      obtain ⟨j, hj_lt, hjeq⟩ : ∃ j < stClean.nkl.toNat, stSw.kl[j]? = stClean.kl[k + 1]? := by
        by_cases hc : 2 ≤ stClean.nkl.toNat ∧ wi ≠ 1#32
        · obtain ⟨hw1, hw_lt⟩ := hwi hc.1
          have hkl_sw : stSw.kl = (stKl0.kl.set 1 (stKl0.kl[wi.toNat]?.getD 0#32)).set wi.toNat
              (stKl0.kl[1]?.getD 0#32) := by dsimp only [stSw]; rw [k1a_ite_t hc]
          by_cases hk_1 : k + 1 = 1
          · refine ⟨wi.toNat, hw_lt, ?_⟩
            rw [hk_1, hkl_sw,
              List.getElem?_set_self (by rw [List.length_set, hsh0.kl_len]; omega),
              hkl0_pos 1 (by omega),
              List.getElem?_eq_getElem (by omega : 1 < stClean.kl.length), Option.getD_some]
          · by_cases hk_w : k + 1 = wi.toNat
            · refine ⟨1, by omega, ?_⟩
              rw [hk_w, hkl_sw,
                List.getElem?_set_ne (by intro h; exact hc.2 (BitVec.eq_of_toNat_eq h)),
                List.getElem?_set_self (by rw [hsh0.kl_len]; omega), hkl0_pos wi.toNat hw1,
                List.getElem?_eq_getElem (by omega : wi.toNat < stClean.kl.length),
                Option.getD_some]
            · refine ⟨k + 1, hk1, ?_⟩
              rw [hkl_sw, List.getElem?_set_ne (Ne.symm hk_w), List.getElem?_set_ne (Ne.symm hk_1),
                hkl0_pos (k + 1) (by omega)]
        · exact ⟨k + 1, hk1, by
            have hkl_sw : stSw.kl = stKl0.kl := by dsimp only [stSw]; rw [k1a_ite_f hc]
            rw [hkl_sw, hkl0_pos (k + 1) (by omega)]⟩
      rw [← hjeq]; exact hmem_of_idx j hj_lt
  · intro k hk1 hk_lt; rw [hsw_nkl] at hk_lt
    obtain ⟨k', hk'1, hk'lt, hkeq⟩ := hbij k hk1 hk_lt
    dsimp only; rw [hkeq, hfr_eq]; exact hkl_nt k' hk'1 hk'lt

public theorem k2a_after_bt_facts {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks stSw ksBt : KittenState} {uip jlvl : BitVec 32}
    (hinvSw : KittenInv L P stSw) (hsyncSw : KittenTrailSynced stSw)
    (hpresSw : KittenAnaPreserved ks stSw)
    (huip_lt : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl)
    (hjlvl_lt : jlvl.toNat < ks.lvl.toNat)
    (hinvBt : KittenInv L P ksBt) (hlvlBt : ksBt.lvl = jlvl)
    (hte_le : ksBt.trl_end.toNat ≤ stSw.trl_end.toNat) (hbtPres : KittenBtPreserved stSw ksBt)
    (hbtKept : ∀ i < ksBt.trl_end.toNat,
      ksBt.trl[i]? = stSw.trl[i]? ∧ ksBt.rsn[(ksBt.trl[i]?.getD 0#32).toNat / 2]? =
        stSw.rsn[(ksBt.trl[i]?.getD 0#32).toNat / 2]? ∧
      (ksBt.lvlArr[(ksBt.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hB1 : ∀ i < stSw.trl_end.toNat,
      (stSw.lvlArr[(stSw.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < ksBt.trl_end.toNat) :
    (¬ ∃ i < ksBt.trl_end.toNat, (ksBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2) ∧
    ksBt.vals[uip.toNat]? = some 0#8 ∧ ksBt.trl_end.toNat < ksBt.nv.toNat ∧
    (∀ l < 2 * ks.nv.toNat, stSw.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < ksBt.trl_end.toNat, (ksBt.trl[j]?.getD 0#32).toNat = l ^^^ 1) ∧
    (∀ d ∈ kittenTrailDecisions ksBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat) ∧
    (∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < ksBt.trl_end.toNat ∧ ksBt.trl[i]? = ks.trl[i]? ∧
      ksBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?) := by
  have hnv_eq : ksBt.nv = ks.nv := hbtPres.nv.trans hpresSw.nv
  have hnv := hinvBt.clauses.nv_le
  have htrl_i : ∀ i < ksBt.trl_end.toNat, ksBt.trl[i]? = ks.trl[i]? := fun i hi =>
    (hbtKept i hi).1.trans (by rw [hpresSw.trl])
  have huip_none : ¬ ∃ i < ksBt.trl_end.toNat,
      (ksBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2 := by
    rintro ⟨i, hi, hiv⟩
    have hkept := hbtPres.lvlArr_kept i hi; rw [hiv, hpresSw.lvlArr] at hkept
    have hle := hinvBt.assign.trl_lvl_le (uip.toNat / 2) (by rw [hnv_eq]; omega)
    rw [hkept, huip_lvl, hlvlBt] at hle; omega
  have huip_v0 : ksBt.vals[uip.toNat]? = some 0#8 := by
    have hlen : uip.toNat < ksBt.vals.length := by
      rw [hinvBt.shapes.vals_len]; rw [hnv_eq] at hnv; omega
    have h0 : ksBt.vals[uip.toNat]?.getD 0#8 = 0#8 := by
      by_cases h : ksBt.vals[uip.toNat]?.getD 0#8 = 0#8
      · exact h
      · exact absurd ((hinvBt.assign.vals_nz_iff_trl uip.toNat
        (by rw [hnv_eq]; exact huip_lt)).mp h) huip_none
    rw [List.getElem?_eq_getElem hlen] at h0 ⊢; exact congrArg some h0
  have hte_lt_nv : ksBt.trl_end.toNat < ksBt.nv.toNat :=
    kitten_trl_end_lt_of_unassigned hinvBt.shapes hnv hinvBt.assign
      (by rw [hnv_eq]; exact huip_lt) (by simp [huip_v0])
  have htrl_len_bt : ksBt.trl_end.toNat ≤ ksBt.trl.length := by
    rw [hinvBt.shapes.trl_len]; have := hinvBt.assign.trl_end_le; omega
  have htrl_len_ks : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [← hpresSw.trl, ← hpresSw.trl_end, hinvSw.shapes.trl_len]
    have := hinvSw.assign.trl_end_le; have := hinvSw.clauses.nv_le; omega
  refine ⟨huip_none, huip_v0, hte_lt_nv, ?_, ?_, ?_⟩
  · intro l hl hval hlv
    obtain ⟨j, hj, hjeq⟩ :=
      kitten_falsified_to_trail hinvSw.assign hsyncSw (by rw [hpresSw.nv]; exact hl) hval
    have hj_lv : (stSw.lvlArr[(stSw.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        jlvl.toNat := by rw [hjeq, k1a_xor1_div2, hpresSw.lvlArr]; exact hlv
    have hj_bt := hB1 j hj hj_lv
    exact ⟨j, hj_bt, by rw [htrl_i j hj_bt, ← hpresSw.trl, hjeq]⟩
  · intro d hd
    obtain ⟨i, hi_bt, hd_eq, hpos_bt, hrsn_bt⟩ := (kitten_mem_trailDecisions_iff htrl_len_bt).mp hd
    have hi_ks : i < ks.trl_end.toNat := by rw [← hpresSw.trl_end]; omega
    have hkept := hbtPres.lvlArr_kept i hi_bt; have hrsn_k := (hbtKept i hi_bt).2.1
    rw [htrl_i i hi_bt] at hd_eq hkept hrsn_k
    rw [hpresSw.lvlArr] at hkept; rw [hpresSw.rsn] at hrsn_k
    have hpos_ks : 0 < (ks.lvlArr[d / 2]?.getD 0#32).toNat := by
      rw [← hd_eq, ← hkept, hd_eq]; exact hpos_bt
    have hrsn_ks : ks.rsn[d / 2]?.getD 0#32 = 0xFFFFFFFF#32 := by
      rw [← hd_eq, ← hrsn_k, hd_eq]; exact hrsn_bt
    have hd_ks : d ∈ kittenTrailDecisions ks :=
      (kitten_mem_trailDecisions_iff htrl_len_ks).mpr ⟨i, hi_ks, hd_eq, hpos_ks, hrsn_ks⟩
    have hlv_le : (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat := by
      have h1 := (hbtKept i hi_bt).2.2; rw [htrl_i i hi_bt, hkept, hd_eq] at h1; exact h1
    exact ⟨i, hi_ks, hd_eq, hd_ks, hlv_le⟩
  · intro i hi hlv
    have hi_bt := hB1 i (by rw [hpresSw.trl_end]; exact hi)
      (by rw [hpresSw.lvlArr, hpresSw.trl]; exact hlv)
    have hkept := hbtPres.lvlArr_kept i hi_bt
    rw [htrl_i i hi_bt, hpresSw.lvlArr] at hkept; exact ⟨hi_bt, htrl_i i hi_bt, hkept⟩

public theorem k2a_assignStep_decisions_eq {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {lit rsn : BitVec 32} (hL : L.Valid) (hinv : KittenInv L P ks)
    (hlit : lit.toNat < 2 * ks.nv.toNat) (hte_lt : ks.trl_end.toNat < ks.nv.toNat)
    (hunass : ¬ ∃ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 = lit.toNat / 2)
    (hnot_dec : ks.lvl = 0#32 ∨ rsn ≠ 0xFFFFFFFF#32) :
    let ks' := kittenAssignStep ks lit rsn
    kittenTrailDecisions ks' = kittenTrailDecisions ks ∧
    (0 < ks'.lvl.toNat → ∃ i < ks'.trl_end.toNat,
      ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = ks'.lvl) ∧
    (∀ i < ks.trl_end.toNat, i < ks'.trl_end.toNat ∧ ks'.trl[i]? = ks.trl[i]? ∧
      ks'.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?) := by
  intro ks'
  have hm := kittenSub_effV_bounds (kittenSubOf_valid hL ks.max_v.toNat)
  have hnv := hinv.clauses.nv_le
  have hte1 : (ks.trl_end + 1#32).toNat = ks.trl_end.toNat + 1 := by bv_omega
  have hv_eq : (lit >>> 1).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit).1
  have hte_len : ks.trl_end.toNat < ks.trl.length := by rw [hinv.shapes.trl_len]; omega
  have hv_len : lit.toNat / 2 < ks.lvlArr.length := by rw [hinv.shapes.lvlArr_len]; omega
  have hr_len : lit.toNat / 2 < ks.rsn.length := by rw [hinv.shapes.rsn_len]; omega
  have htr_self : ks'.trl[ks.trl_end.toNat]? = some lit := List.getElem?_set_self hte_len
  have htr_old : ∀ k < ks.trl_end.toNat, ks'.trl[k]? = ks.trl[k]? := fun k hk =>
    List.getElem?_set_ne (by omega)
  have hlv_self : ks'.lvlArr[lit.toNat / 2]? = some ks.lvl := by
    dsimp only [ks', kittenAssignStep]; rw [hv_eq]; exact List.getElem?_set_self hv_len
  have hlv_ne : ∀ v, v ≠ lit.toNat / 2 → ks'.lvlArr[v]? = ks.lvlArr[v]? := fun v hne => by
    dsimp only [ks', kittenAssignStep]; rw [hv_eq]; exact List.getElem?_set_ne (Ne.symm hne)
  have hrs_self : ks'.rsn[lit.toNat / 2]? = some rsn := by
    dsimp only [ks', kittenAssignStep]; rw [hv_eq]; exact List.getElem?_set_self hr_len
  have hrs_ne : ∀ v, v ≠ lit.toNat / 2 → ks'.rsn[v]? = ks.rsn[v]? := fun v hne => by
    dsimp only [ks', kittenAssignStep]; rw [hv_eq]; exact List.getElem?_set_ne (Ne.symm hne)
  have htrl_take : ks'.trl.take ks'.trl_end.toNat = ks.trl.take ks.trl_end.toNat ++ [lit] := by
    change (ks.trl.set ks.trl_end.toNat lit).take (ks.trl_end + 1#32).toNat = _
    rw [hte1, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
      List.getElem?_set_self hte_len, Option.toList_some]
  have hnot_cond : ¬ (0 < ks.lvl.toNat ∧ rsn = 0xFFFFFFFF#32) := by
    rcases hnot_dec with h0 | hne
    · rw [h0]; simp
    · exact fun h => hne h.2
  refine ⟨?_,
    fun _ => ⟨ks.trl_end.toNat, (by change ks.trl_end.toNat < (ks.trl_end + 1#32).toNat; omega),
      by rw [htr_self, Option.getD_some, hlv_self, Option.getD_some]; rfl⟩,
    fun i hi => ⟨(by change i < (ks.trl_end + 1#32).toNat; omega), htr_old i hi,
      hlv_ne _ fun h => hunass ⟨i, hi, h⟩⟩⟩
  unfold kittenTrailDecisions
  rw [htrl_take, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    hlv_self, hrs_self, Option.getD_some, Option.getD_some, k1a_ite_f hnot_cond, List.append_nil]
  refine k1a_filterMap_congr fun x hx => ?_
  rw [List.mem_take_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
  have hne_v : (ks.trl[i]'(by omega)).toNat / 2 ≠ lit.toNat / 2 := fun h =>
    hunass ⟨i, by omega, by
      rw [List.getElem?_eq_getElem (by omega : i < ks.trl.length), Option.getD_some]; exact h⟩
  rw [hlv_ne _ hne_v, hrs_ne _ hne_v]

public theorem k2a_clear_flags_tail {L : KittenLayout} {ks stB : KittenState}
    {fls : List (BitVec 32)} (htlB : kittenTailEq L ks stB)
    (htl_fl : ∀ v, stB.nv.toNat ≤ v → v < stB.max_v.toNat → fls[v]? = stB.flags[v]?) :
    kittenTailEq L ks { stB with flags := fls } := by
  refine kittenTailEq_trans htlB ⟨rfl, rfl, fun v hv hvm => ?_⟩
  exact ⟨rfl, rfl, htl_fl v hv hvm, rfl, rfl, rfl, rfl⟩

public theorem k2a_setQueue_tail {L : KittenLayout} {ksBt : KittenState}
    {qf ql qs qst : BitVec 32} {qp qn qsa : List (BitVec 32)} :
    kittenTailEq L ksBt
      { ksBt with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                  qprev := qp, qnext := qn, qstampArr := qsa } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem k2a_nkl2_watch_prep {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stSw ksBt st5 : KittenState} {ar7 : List (BitVec 32)} {uip : BitVec 32}
    (hE : E.Valid) (hinv5 : KittenInv E.cap P st5) (hmv5 : st5.max_v = E.mv32)
    (hst5_eq : ∃ qf ql qs qst qp qn qsa, st5 =
      { ksBt with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                  qprev := qp, qnext := qn, qstampArr := qsa })
    (hbtPres : KittenBtPreserved stSw ksBt) (hpresSw : KittenAnaPreserved ks stSw)
    (hsw0 : stSw.kl[0]? = some uip) (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (hsw1_lt : (stSw.kl[1]?.getD 0#32).toNat < 2 * stSw.nv.toNat)
    (hte_lt_nv : ksBt.trl_end.toNat < ksBt.nv.toNat) (har7_len : ar7.length = E.acap) :
    let stM : KittenState :=
      { st5 with
        arena := ar7
        alen := st5.alen + st5.nkl
        clOff := st5.clOff.set st5.nc.toNat st5.alen
        clSz := st5.clSz.set st5.nc.toNat st5.nkl
        nc := st5.nc + 1#32 }
    let stW := kittenWatchStep stM st5.nc (st5.kl[0]?.getD 0#32) (st5.kl[1]?.getD 0#32)
    stM.ShapesOk E ∧ stM.max_v = E.mv32 ∧ stM.max_cl = E.mc32 ∧
    (stM.kl[0]?.getD 0#32).toNat < 2 * stM.nv.toNat ∧
    (stM.kl[1]?.getD 0#32).toNat < 2 * stM.nv.toNat ∧
    stW.ShapesOk E ∧ stW.max_v = E.mv32 ∧
    kittenWatchStep stM st5.nc (stM.kl[0]?.getD 0#32) (stM.kl[1]?.getD 0#32) = stW ∧
    stW.trl_end.toNat < stW.nv.toNat := by
  intro stM stW
  obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hst5⟩ := hst5_eq
  have hsh5 := kittenInv_shapes_at hE hinv5 hmv5
  have hcl5 := kittenInv_clauses_at hE hinv5 hmv5
  have hshM : stM.ShapesOk E :=
    { hsh5 with
      clOff_len := by simp [stM, hsh5.clOff_len]
      clSz_len := by simp [stM, hsh5.clSz_len]
      arena_len := har7_len }
  have hshW : stW.ShapesOk E := kittenWatchStep_preserves_shapes hshM _ _ _
  have hbt_nv : ksBt.nv = ks.nv := hbtPres.nv.trans hpresSw.nv
  have hk0 : (stM.kl[0]?.getD 0#32).toNat < 2 * stM.nv.toNat := by
    change (st5.kl[0]?.getD 0#32).toNat < 2 * st5.nv.toNat
    rw [hst5, hbtPres.kl, hsw0, Option.getD_some]
    dsimp only; rw [hbt_nv]; omega
  have hk1 : (stM.kl[1]?.getD 0#32).toNat < 2 * stM.nv.toNat := by
    change (st5.kl[1]?.getD 0#32).toNat < 2 * st5.nv.toNat
    rw [hst5, hbtPres.kl, hbtPres.nv]
    have h1 := hsw1_lt; rw [hpresSw.nv, ← hbt_nv] at h1; omega
  have hteW : stW.trl_end.toNat < stW.nv.toNat := by
    change st5.trl_end.toNat < st5.nv.toNat; rw [hst5]; exact hte_lt_nv
  exact ⟨hshM, hmv5, hcl5.max_cl_eq, hk0, hk1, hshW, hmv5, rfl, hteW⟩

public theorem k2a_ana_loop_p_facts {E : KittenSub} {P : (Nat → Bool) → Prop} {st : KittenState}
    {idx_bv : BitVec 32} (hinvL : KittenAnaInv E P st idx_bv.toNat) (hidx_pos : 0 < idx_bv.toNat)
    (hidx_sub : (idx_bv - 1#32).toNat = idx_bv.toNat - 1) :
    let p := st.trl[idx_bv.toNat - 1]?.getD 0#32
    idx_bv.toNat - 1 < st.trl_end.toNat ∧ (idx_bv - 1#32).toNat < E.effV ∧
    p.toNat < 2 * st.nv.toNat ∧ (p >>> 1).toNat = p.toNat / 2 ∧ (p >>> 1).toNat < E.effV ∧
    idx_bv.toNat = (idx_bv.toNat - 1) + 1 ∧ st.trl[(idx_bv - 1#32).toNat]?.getD 0#32 = p ∧
    (st.trl[(idx_bv - 1#32).toNat]?.getD 0#32 >>> 1).toNat < E.effV := by
  intro p
  have hidx'_lt : idx_bv.toNat - 1 < st.trl_end.toNat := by have := hinvL.idx_le; omega
  have hidx'_mv : (idx_bv - 1#32).toNat < E.effV := by
    rw [hidx_sub]; have := hinvL.assign.trl_end_le; have := hinvL.nv_le; omega
  have htrl_lenL : st.trl_end.toNat ≤ st.trl.length := by
    rw [hinvL.shapes.trl_len]; have := hinvL.assign.trl_end_le; have := hinvL.nv_le; omega
  have hp_lt : p.toNat < 2 * st.nv.toNat :=
    hinvL.assign.trl_lt _ (kitten_mem_trailLits_of_lt hidx'_lt htrl_lenL)
  obtain ⟨hpv_eq, hpv_lt⟩ := k1_bv32_div2_lt hp_lt
  have hpv_mv : (p >>> 1).toNat < E.effV := by have := hinvL.nv_le; omega
  have hp_eq : st.trl[(idx_bv - 1#32).toNat]?.getD 0#32 = p := by rw [hidx_sub]
  exact ⟨hidx'_lt, hidx'_mv, hp_lt, hpv_eq, hpv_mv, by omega, hp_eq, by rw [hp_eq]; exact hpv_mv⟩

public theorem k2a_ana_mtf_exit_inv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stF stSw ksBt st5 : KittenState} {uip : BitVec 32} (hE : E.Valid)
    (hinvBt : KittenInv E.cap P ksBt) (hmvBt : ksBt.max_v = E.mv32)
    (hsyncBt : KittenTrailSynced ksBt) (htl_bt : kittenTailEq E.cap ks ksBt)
    (hbtPres : KittenBtPreserved stSw ksBt) (_hsw_nkl : stSw.nkl = stF.nkl)
    (hsw_mem :
      ∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
        x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat)
    (hent_uip :
      kittenSemEntails P (uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat))
    (hsh5 : st5.ShapesOk E)
    (hst5_eq : ∃ qf ql qs qst qp qn qsa, st5 =
      { ksBt with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                  qprev := qp, qnext := qn, qstampArr := qsa }) :
    KittenInv E.cap P st5 ∧ KittenTrailSynced st5 ∧ kittenTailEq E.cap ks st5 ∧
    kittenSemEntails P ((st5.kl.take st5.nkl.toNat).map BitVec.toNat) ∧
    st5.acap.toNat = E.acap ∧ st5.max_cl.toNat = E.maxCl := by
  obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hst5⟩ := hst5_eq
  have hac := kittenSub_acap_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hinv5 : KittenInv E.cap P st5 := by
    rw [hst5] at hsh5 ⊢
    exact k1a_setQueue_preserves_inv hE hinvBt hmvBt
      hsh5.qprev_len hsh5.qnext_len hsh5.qstampArr_len
  have hmv5 : st5.max_v = E.mv32 := by rw [hst5]; exact hmvBt
  have hcl5 := kittenInv_clauses_at hE hinv5 hmv5
  have hsync5 : KittenTrailSynced st5 := by rw [hst5]; exact hsyncBt
  have htl_st5 : kittenTailEq E.cap ks st5 := by
    rw [hst5]
    exact kittenTailEq_trans htl_bt (k2a_setQueue_tail (qf := qf) (ql := ql) (qs := qs)
      (qst := qst) (qp := qp) (qn := qn) (qsa := qsa))
  have hent_kl5 : kittenSemEntails P ((st5.kl.take st5.nkl.toNat).map BitVec.toNat) := by
    rw [hst5, hbtPres.kl, hbtPres.nkl]
    exact kittenSemEntails_subset hsw_mem hent_uip
  have hca5 : st5.acap.toNat = E.acap := by
    rw [hcl5.acap_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)]
  have hmc5 : st5.max_cl.toNat = E.maxCl := by
    rw [hcl5.max_cl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hinv5, hsync5, htl_st5, hent_kl5, hca5, hmc5⟩

/-! ## 4. Loop-Exit, Clear-Flags, Jump-Level, & Postcondition Helpers -/

public structure K2AnaBrkPost (E : KittenSub) (P : (Nat → Bool) → Prop) (ks : KittenState)
    (uip : BitVec 32) (st : KittenState) : Prop where
  sh : st.ShapesOk E
  pres : KittenAnaPreserved ks st
  tail : kittenTailEq E.cap ks st
  nkl_pos : 1 ≤ st.nkl.toNat
  nkl_le : st.nkl.toNat ≤ st.nv.toNat
  nana_le : st.nana.toNat ≤ st.nv.toNat
  ana_lt : ∀ i < st.nana.toNat, (st.ana[i]?.getD 0#32).toNat < st.nv.toNat
  flags_seen : ∀ v < st.nv.toNat,
    ((st.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < st.nana.toNat, (st.ana[i]?.getD 0#32).toNat = v
  uip_ok : uip ≠ 0xFFFFFFFF#32 →
    uip.toNat < 2 * st.nv.toNat ∧ st.lvlArr[uip.toNat / 2]?.getD 0#32 = st.lvl ∧
    (∀ i, 1 ≤ i → i < st.nkl.toNat →
      let l := (st.kl[i]?.getD 0#32).toNat
      l < 2 * st.nv.toNat ∧ 0 < (st.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (st.lvlArr[l / 2]?.getD 0#32).toNat < st.lvl.toNat ∧ st.vals[l]? = some 2#8) ∧
    kittenSemEntails P (uip.toNat :: ((st.kl.take st.nkl.toNat).drop 1).map BitVec.toNat)

public theorem k2AnaBrkPost_of_uip_ff {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks st : KittenState} {idx : Nat} (hinv : KittenAnaInv E P st idx)
    (hp : KittenAnaPreserved ks st) (htl : kittenTailEq E.cap ks st) :
    K2AnaBrkPost E P ks 0xFFFFFFFF#32 st :=
  ⟨hinv.shapes, hp, htl, hinv.nkl_pos, hinv.nkl_le, hinv.nana_le, hinv.ana_lt, hinv.flags_seen,
   fun h => absurd rfl h⟩

public theorem k2a_clear_flags_exit {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stB : KittenState} {uip : BitVec 32} {fls : List (BitVec 32)}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hBrk : K2AnaBrkPost E P ks uip stB)
    (hfls_len : fls.length = E.effV) (hna_mv : stB.nana.toNat ≤ E.effV)
    (hnk_mv : stB.nkl.toNat ≤ E.effV)
    (hcl_done : ∀ v < stB.nv.toNat, (∃ j < stB.nana.toNat, (stB.ana[j]?.getD 0#32).toNat = v) →
      (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hcl_orig : ∀ v < stB.nv.toNat, (stB.flags[v]?.getD 0#32 &&& 2#32) = 0#32 →
      (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (htl_fl : ∀ v, stB.nv.toNat ≤ v → v < E.effV → fls[v]? = stB.flags[v]?) :
    let stF : KittenState := { stB with flags := fls }
    KittenInv E.cap P stF ∧ KittenTrailSynced stF ∧ KittenAnaPreserved ks stF ∧
      kittenTailEq E.cap ks stF := by
  intro stF
  have hfl_clean : ∀ v < stF.nv.toNat, (stF.flags[v]?.getD 0#32 &&& 2#32) = 0#32 := by
    intro v hv; dsimp only [stF] at hv ⊢
    by_cases hnz : (stB.flags[v]?.getD 0#32 &&& 2#32) = 0#32
    · exact hcl_orig v hv hnz
    · exact hcl_done v hv ((hBrk.flags_seen v hv).mp hnz)
  have hshF : stF.ShapesOk E := { hBrk.sh with flags_len := hfls_len }
  have hpresF : KittenAnaPreserved ks stF :=
    kittenAnaPreserved_trans hBrk.pres (kittenAnaPreserved_frame _)
  have ⟨hinvF, hsyncF⟩ :=
    k1a_inv_of_ana_clean hE hinv hmv hsync hshF hpresF hnk_mv hna_mv hfl_clean
  exact ⟨hinvF, hsyncF, hpresF, k2a_clear_flags_tail hBrk.tail fun v hv hvm =>
    htl_fl v hv (by rw [hBrk.tail.2.1, hmv, kittenSub_mv32_toNat hE] at hvm; exact hvm)⟩

public theorem k2a_clear_flags_step_inv {stB : KittenState} {ai : BitVec 32}
    {fls : List (BitVec 32)} {E : KittenSub} (hfls_len : fls.length = E.effV)
    (hnvB : stB.nv.toNat ≤ E.effV) (hai_lt : ai.toNat < stB.nana.toNat)
    (hav_lt : (stB.ana[ai.toNat]?.getD 0#32).toNat < stB.nv.toNat)
    (hai1 : (ai + 1#32).toNat = ai.toNat + 1)
    (hcl_done : ∀ v < stB.nv.toNat, (∃ j < ai.toNat, (stB.ana[j]?.getD 0#32).toNat = v) →
      (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hcl_orig : ∀ v < stB.nv.toNat, (stB.flags[v]?.getD 0#32 &&& 2#32) = 0#32 →
      (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (htl_fl : ∀ v, stB.nv.toNat ≤ v → v < E.effV → fls[v]? = stB.flags[v]?) :
    let av := (stB.ana[ai.toNat]?.getD 0#32).toNat
    let fls' := fls.set av (fls[av]?.getD 0#32 &&& ~~~2#32)
    (ai + 1#32).toNat ≤ stB.nana.toNat ∧ fls'.length = E.effV ∧
    (∀ v < stB.nv.toNat, (∃ j < (ai + 1#32).toNat, (stB.ana[j]?.getD 0#32).toNat = v) →
      (fls'[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
    (∀ v < stB.nv.toNat, (stB.flags[v]?.getD 0#32 &&& 2#32) = 0#32 →
      (fls'[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
    (∀ v, stB.nv.toNat ≤ v → v < E.effV → fls'[v]? = stB.flags[v]?) := by
  intro av fls'
  have hav_len : av < fls.length := by rw [hfls_len]; omega
  refine ⟨by rw [hai1]; omega, by simp [fls', hfls_len], ?_, ?_, ?_⟩
  · intro v hv ⟨j, hj, hjeq⟩; rw [hai1] at hj
    by_cases hvv : v = av
    · subst hvv; simp only [fls', List.getElem?_set_self hav_len, Option.getD_some]
      exact k1a_fl_andnot2_and2_zero _
    · simp only [fls', List.getElem?_set_ne (Ne.symm hvv)]
      by_cases hja : j = ai.toNat
      · subst hja; exact absurd hjeq.symm hvv
      · exact hcl_done v hv ⟨j, by omega, hjeq⟩
  · intro v hv h0; by_cases hvv : v = av
    · subst hvv; simp only [fls', List.getElem?_set_self hav_len, Option.getD_some]
      exact k1a_fl_andnot2_and2_zero _
    · simp only [fls', List.getElem?_set_ne (Ne.symm hvv)]; exact hcl_orig v hv h0
  · intro v hv hvm; simp only [fls', List.getElem?_set_ne (by omega : av ≠ v)]
    exact htl_fl v hv hvm

@[expose] public def K2AnaQSt (ksBt st5 : KittenState) : Prop :=
  ∃ qf ql qs qst qp qn qsa, st5 =
    { ksBt with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                qprev := qp, qnext := qn, qstampArr := qsa }

@[expose] public def K2JlvlInv (stF : KittenState) (ks_lvl jlvl wi i : BitVec 32) : Prop :=
  1 ≤ i.toNat ∧ i.toNat ≤ stF.nkl.toNat ∧ jlvl.toNat < ks_lvl.toNat ∧
  (i.toNat = 1 → jlvl = 0#32 ∧ wi = 1#32) ∧
  (2 ≤ i.toNat → 1 ≤ wi.toNat ∧ wi.toNat < i.toNat ∧ 0 < jlvl.toNat ∧
    stF.lvlArr[(stF.kl[wi.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl) ∧
  (∀ k, 1 ≤ k → k < i.toNat →
    (stF.lvlArr[(stF.kl[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat)

public theorem k2a_lvl_loop_prep {E : KittenSub} {P : (Nat → Bool) → Prop} {stF : KittenState}
    {ks_lvl jlvl wi i : BitVec 32} (hE : E.Valid) (hinvF : KittenInv E.cap P stF)
    (hmvF : stF.max_v = E.mv32) (hstF_lvl : stF.lvl = ks_lvl)
    (hinvJ : K2JlvlInv stF ks_lvl jlvl wi i) (hi_lt : i.toNat < stF.nkl.toNat)
    (hkl_ntF : ∀ k, 1 ≤ k → k < stF.nkl.toNat →
      let l := (stF.kl[k]?.getD 0#32).toNat
      l < 2 * stF.nv.toNat ∧ 0 < (stF.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (stF.lvlArr[l / 2]?.getD 0#32).toNat < stF.lvl.toNat ∧ stF.vals[l]? = some 2#8)
    {uip : BitVec 32} :
    let stKl0 : KittenState := { stF with kl := stF.kl.set 0 uip }
    let il := stF.lvlArr[(stF.kl[i.toNat]?.getD 0#32).toNat / 2]?.getD 0#32
    i.toNat < E.effV ∧ (stKl0.kl[i.toNat]?.getD 0#32 >>> 1).toNat =
      (stF.kl[i.toNat]?.getD 0#32).toNat / 2 ∧
    (stKl0.kl[i.toNat]?.getD 0#32 >>> 1).toNat < E.effV ∧ (i + 1#32).toNat = i.toNat + 1 ∧
    stKl0.lvlArr = stF.lvlArr ∧
    (jlvl.toNat < il.toNat → K2JlvlInv stF ks_lvl il i (i + 1#32)) ∧
    (il.toNat ≤ jlvl.toNat → K2JlvlInv stF ks_lvl jlvl wi (i + 1#32)) := by
  intro stKl0 il
  obtain ⟨hi1, _, hj_lt, hi_eq1, hi_ge2, hall_le⟩ := hinvJ
  have hclF := kittenInv_clauses_at hE hinvF hmvF
  have hm_v := kittenSub_effV_bounds hE; have hnv := hclF.nv_le; have hnkl := hclF.nkl_le
  have hnt := hkl_ntF i.toNat hi1 hi_lt; dsimp only at hnt
  have hkl0_i : stKl0.kl[i.toNat]? = stF.kl[i.toNat]? := List.getElem?_set_ne (by omega)
  have hlv_div : (stKl0.kl[i.toNat]?.getD 0#32 >>> 1).toNat =
      (stF.kl[i.toNat]?.getD 0#32).toNat / 2 := by rw [hkl0_i]; exact (k1_bv32_div2_lt hnt.1).1
  have hi1_add : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
  refine ⟨by omega, hlv_div, by rw [hlv_div]; omega, hi1_add, rfl,
    fun hgt => ⟨by rw [hi1_add]; omega, by rw [hi1_add]; omega,
      by rw [← hstF_lvl]; exact hnt.2.2.1, fun h => by rw [hi1_add] at h; omega,
      fun _ => ⟨hi1, by rw [hi1_add]; omega, hnt.2.1, rfl⟩,
      fun k hk1 hk_lt => by
        rw [hi1_add] at hk_lt; by_cases hki : k = i.toNat
        · subst hki; exact le_refl _
        · have := hall_le k hk1 (by omega); omega⟩,
    fun hle => by
      have hi_ge2_cur : 2 ≤ i.toNat := by
        by_cases h1 : i.toNat = 1
        · have hj0 := (hi_eq1 h1).1; rw [hj0] at hle; simp [il] at hle; have := hnt.2.1; omega
        · omega
      obtain ⟨hw1, hw_lt, hj_pos, hw_lvl⟩ := hi_ge2 hi_ge2_cur
      exact ⟨by rw [hi1_add]; omega, by rw [hi1_add]; omega, hj_lt,
        fun h => by rw [hi1_add] at h; omega,
        fun _ => ⟨hw1, by rw [hi1_add]; omega, hj_pos, hw_lvl⟩,
        fun k hk1 hk_lt => by
          rw [hi1_add] at hk_lt; by_cases hki : k = i.toNat
          · subst hki; exact hle
          · exact hall_le k hk1 (by omega)⟩⟩

public theorem k2a_arena_copy_step {st5 : KittenState} {i7 : BitVec 32}
    {ar7 : List (BitVec 32)} {E : KittenSub} (har7_len : ar7.length = E.acap)
    (hkl_len : st5.kl.length = E.effV) (hi7_lt : i7.toNat < st5.nkl.toNat)
    (hnkl_le : st5.nkl.toNat ≤ E.effV) (hfit : st5.alen.toNat + st5.nkl.toNat ≤ E.acap)
    (hi7_1 : (i7 + 1#32).toNat = i7.toNat + 1)
    (har7_old : ∀ k < st5.alen.toNat, ar7[k]? = st5.arena[k]?)
    (har7_lits : ∀ k < i7.toNat, ar7[st5.alen.toNat + k]? = st5.kl[k]?) :
    let ar7' := ar7.set (st5.alen.toNat + i7.toNat) (st5.kl[i7.toNat]?.getD 0#32)
    (i7 + 1#32).toNat ≤ st5.nkl.toNat ∧ ar7'.length = E.acap ∧
    (∀ k < st5.alen.toNat, ar7'[k]? = st5.arena[k]?) ∧
    (∀ k < (i7 + 1#32).toNat, ar7'[st5.alen.toNat + k]? = st5.kl[k]?) := by
  intro ar7'
  refine ⟨by rw [hi7_1]; omega, by simp [ar7', har7_len],
    fun k hk => by rw [List.getElem?_set_ne (by omega)]; exact har7_old k hk,
    fun k hk => by
      rw [hi7_1] at hk; by_cases hki : k = i7.toNat
      · subst hki; rw [List.getElem?_set_self (by omega),
          List.getElem?_eq_getElem (by rw [hkl_len]; omega), Option.getD_some]
      · rw [List.getElem?_set_ne (by omega)]; exact har7_lits k (by omega)⟩

public theorem k2a_ana_uip_exit_post {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks st st1 : KittenState} {p : BitVec 32} {idx' : Nat}
    (hinv1 : KittenAnaInv E P { st with openCnt := st.openCnt - 1#32 } idx')
    (hpresL : KittenAnaPreserved ks st)
    (hpres1 : KittenAnaPreserved st { st with openCnt := st.openCnt - 1#32 })
    (htlL : kittenTailEq E.cap ks st)
    (htl1' : kittenTailEq E.cap st { st with openCnt := st.openCnt - 1#32 })
    (hst1_eq : st1 = { st with openCnt := st.openCnt - 1#32 })
    (hop0 : st1.openCnt = 0#32) (hp_lt : p.toNat < 2 * st.nv.toNat)
    (hlvl_hit : st.lvlArr[p.toNat / 2]?.getD 0#32 = st.lvl)
    (hent_hit : kittenSemEntails P ((p.toNat ^^^ 1) ::
      kittenResolventLits { st with openCnt := st.openCnt - 1#32 } idx')) :
    K2AnaBrkPost E P ks (p ^^^ 1#32) st1 := by
  subst hst1_eq
  have hkl_eq := k2a_uip_exit hinv1 hop0
  rw [hkl_eq] at hent_hit
  have huip_eq : (p ^^^ 1#32).toNat = p.toNat ^^^ 1 := by simp
  have huip_lt : (p ^^^ 1#32).toNat < 2 * st.nv.toNat := by
    rw [huip_eq]; rcases k1_nat_xor1_cases p.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have huip_lvl : st.lvlArr[(p ^^^ 1#32).toNat / 2]?.getD 0#32 = st.lvl := by
    rw [huip_eq, k1a_xor1_div2]; exact hlvl_hit
  exact ⟨hinv1.shapes, kittenAnaPreserved_trans hpresL hpres1, kittenTailEq_trans htlL htl1',
    hinv1.nkl_pos, hinv1.nkl_le, hinv1.nana_le, hinv1.ana_lt, hinv1.flags_seen,
    fun _ => ⟨huip_lt, huip_lvl, fun i hi1 hi2 =>
      let hk := hinv1.kl_nonTop i hi1 hi2; ⟨hk.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2⟩,
      by rw [huip_eq]; exact hent_hit⟩⟩

public theorem k2a_init_clause_res {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {confl_cid : BitVec 32} (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hconfl_lt : confl_cid.toNat < ks.nc.toNat)
    (hconfl_fals : ∀ l ∈ kittenClauseLits ks confl_cid.toNat, ks.vals[l]? = some 2#8) :
    let ks0 : KittenState := { ks with nkl := 1#32, nana := 0#32, openCnt := 0#32 }
    ∀ l ∈ kittenClauseLits ks0 confl_cid.toNat, l / 2 ≠ (0xFFFFFFFF#32 : BitVec 32).toNat →
      ks0.vals[l]? = some 2#8 ∧ (ks0.lvlArr[l / 2]?.getD 0#32 = ks0.lvl →
        ∃ j < ks.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat = l ^^^ 1) := by
  intro ks0 l hl _; have hwf := hinv.clauses.cl_wf confl_cid.toNat hconfl_lt
  exact ⟨hconfl_fals l hl, fun _ =>
    kitten_falsified_to_trail hinv.assign hsync (hwf.2.2.1 l hl) (hconfl_fals l hl)⟩

public theorem k2a_kl_take1_eq {st5 ksBt stSw : KittenState} {nkl uip : BitVec 32}
    (hst5 : st5.kl = ksBt.kl ∧ st5.nkl = ksBt.nkl) (hkl : ksBt.kl = stSw.kl)
    (hnkl : ksBt.nkl = nkl) (hnkl1 : nkl = 1#32) (hsw0 : stSw.kl[0]? = some uip) :
    (st5.kl.take st5.nkl.toNat).map BitVec.toNat = [uip.toNat] := by
  rw [hst5.1, hst5.2, hkl, hnkl, hnkl1]
  change (stSw.kl.take 1).map BitVec.toNat = [uip.toNat]
  rw [List.take_add_one, List.take_zero, List.nil_append, hsw0, Option.toList_some]; rfl

public theorem k2a_assign_finish_post {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks ksBt stF : KittenState} {uip rsn jlvl : BitVec 32}
    (hE : E.Valid)
    (hinvF : KittenInv E.cap P stF) (hsyncF : KittenTrailSynced stF)
    (htl_stF : kittenTailEq E.cap ks stF)
    (e_nv : stF.nv = ks.nv) (e_na : stF.nassump = ks.nassump) (e_as : stF.assump = ks.assump)
    (e_in : stF.incons = ks.incons) (e_st : stF.status = ks.status) (e_nq : stF.neq = ks.neq)
    (e_lvl : stF.lvl = jlvl) (e_te : stF.trl_end = ksBt.trl_end) (e_tr : stF.trl = ksBt.trl)
    (e_la : stF.lvlArr = ksBt.lvlArr) (e_rs : stF.rsn = ksBt.rsn)
    (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_ltF : uip.toNat < 2 * stF.nv.toNat) (huip_none : ¬ ∃ i < ksBt.trl_end.toNat,
      (ksBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2)
    (huip_v0 : stF.vals[uip.toNat]? = some 0#8) (hte_lt_nv : ksBt.trl_end.toNat < ksBt.nv.toNat)
    (hnv_bt : stF.nv = ksBt.nv)
    (hlvl0 : stF.lvl = 0#32 → kittenSemEntails P [uip.toNat])
    (hnon0 : rsn = 0xFFFFFFFF#32 → stF.lvl = 0#32)
    (hmem_cid : rsn = 0xFFFFFFFF#32 ∨ (rsn.toNat < stF.nc.toNat ∧
      uip.toNat ∈ kittenClauseLits stF rsn.toNat ∧
      ∀ l ∈ kittenClauseLits stF rsn.toNat, l ≠ uip.toNat →
        ∃ j < stF.trl_end.toNat, (stF.trl[j]?.getD 0#32).toNat = l ^^^ 1))
    (hdec_ks : ∀ d ∈ kittenTrailDecisions ksBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < ksBt.trl_end.toNat ∧ ksBt.trl[i]? = ks.trl[i]? ∧
      ksBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?)
    (hnot_dec : stF.lvl = 0#32 ∨ rsn ≠ 0xFFFFFFFF#32) :
    KittenAnalyzePost E P ks (kittenAssignStep stF uip rsn) true := by
  obtain ⟨hinvFin, hsyncFin⟩ := kittenAssignStep_preserves_inv hE.1 hinvF hsyncF huip_ltF huip_v0
    hlvl0 (fun hl hrs => absurd (hnon0 hrs) (by bv_omega)) hmem_cid
  obtain ⟨hdecFin, hlwFin, htrFin⟩ := k2a_assignStep_decisions_eq hE.1 hinvF huip_ltF
    (by rw [e_te, hnv_bt]; exact hte_lt_nv) (by rw [e_te, e_tr]; exact huip_none) hnot_dec
  have f_lvl : (kittenAssignStep stF uip rsn).lvl = jlvl := e_lvl
  have f_dec : kittenTrailDecisions (kittenAssignStep stF uip rsn) = kittenTrailDecisions ksBt := by
    rw [hdecFin]; unfold kittenTrailDecisions; rw [e_te, e_tr, e_la, e_rs]
  have htlFin := kittenTailEq_trans htl_stF (kittenTailEq_of_assignStep uip rsn huip_ltF)
  exact ⟨hinvFin, hsyncFin, e_nv, htlFin, e_na, e_as, e_in, e_st, e_nq,
    fun _ => ⟨by rw [f_lvl]; exact hj_lt, hlwFin,
      fun d hd => by rw [f_dec] at hd; rw [f_lvl]; exact hdec_ks d hd,
      fun i hi hlv => by
        rw [f_lvl] at hlv
        obtain ⟨hi_bt, ht_bt, hl_bt⟩ := hA2_bt i hi hlv
        obtain ⟨hi_f, ht_f, hl_f⟩ := htrFin i (by rw [e_te]; exact hi_bt)
        rw [e_tr] at ht_f hl_f; rw [e_la, ht_bt] at hl_f
        exact ⟨hi_f, ht_f.trans ht_bt, hl_f.trans hl_bt⟩⟩⟩

public theorem k2a_nkl1_finish {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stSw ksBt st5 : KittenState} {uip jlvl : BitVec 32}
    (hE : E.Valid) (hinv5 : KittenInv E.cap P st5) (hsync5 : KittenTrailSynced st5)
    (hst5_eq : K2AnaQSt ksBt st5)
    (hbtPres : KittenBtPreserved stSw ksBt) (hpresSw : KittenAnaPreserved ks stSw)
    (htl_st5 : kittenTailEq E.cap ks st5) (hlvlBt : ksBt.lvl = jlvl) (hj0 : jlvl = 0#32)
    (hj_lt : jlvl.toNat < ks.lvl.toNat) (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_none : ¬ ∃ i < ksBt.trl_end.toNat,
      (ksBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2)
    (huip_v0 : ksBt.vals[uip.toNat]? = some 0#8) (hte_lt_nv : ksBt.trl_end.toNat < ksBt.nv.toNat)
    (hent_uip : kittenSemEntails P [uip.toNat])
    (hdec_ks : ∀ d ∈ kittenTrailDecisions ksBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < ksBt.trl_end.toNat ∧ ksBt.trl[i]? = ks.trl[i]? ∧
      ksBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?) :
    KittenAnalyzePost E P ks (kittenAssignStep st5 uip 0xFFFFFFFF#32) true := by
  obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hst5⟩ := hst5_eq
  have hbt_nv : ksBt.nv = ks.nv := hbtPres.nv.trans hpresSw.nv
  have hst5_lvl0 : st5.lvl = 0#32 := by rw [hst5, hlvlBt, hj0]
  exact k2a_assign_finish_post hE hinv5 hsync5 htl_st5 (by rw [hst5]; exact hbt_nv)
    (by rw [hst5]; exact hbtPres.nassump.trans hpresSw.nassump)
    (by rw [hst5]; exact hbtPres.assump.trans hpresSw.assump)
    (by rw [hst5]; exact hbtPres.incons.trans hpresSw.incons)
    (by rw [hst5]; exact hbtPres.status.trans hpresSw.status)
    (by rw [hst5]; exact hbtPres.neq.trans hpresSw.neq)
    (by rw [hst5, hlvlBt]) (by rw [hst5]) (by rw [hst5]) (by rw [hst5]) (by rw [hst5])
    hj_lt (by rw [hst5, hbt_nv]; exact huip_lt_k) huip_none (by rw [hst5]; exact huip_v0)
    hte_lt_nv (by rw [hst5]) (fun _ => hent_uip) (fun _ => hst5_lvl0) (Or.inl rfl)
    hdec_ks hA2_bt (Or.inl hst5_lvl0)

public theorem k2a_nkl2_assign_finish {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stSw ksBt st5 : KittenState} {uip jlvl : BitVec 32} {ar7 : List (BitVec 32)}
    (hE : E.Valid) (hinv5 : KittenInv E.cap P st5) (hmv5 : st5.max_v = E.mv32)
    (hsync5 : KittenTrailSynced st5) (hst5_eq : K2AnaQSt ksBt st5)
    (hbtPres : KittenBtPreserved stSw ksBt) (hpresSw : KittenAnaPreserved ks stSw)
    (htl_st5 : kittenTailEq E.cap ks st5) (hlvlBt : ksBt.lvl = jlvl)
    (hj_lt : jlvl.toNat < ks.lvl.toNat) (hjlvl_pos : 0 < jlvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_none : ¬ ∃ i < ksBt.trl_end.toNat,
      (ksBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2)
    (huip_v0 : ksBt.vals[uip.toNat]? = some 0#8) (hte_lt_nv : ksBt.trl_end.toNat < ksBt.nv.toNat)
    (hkl_bt_trl : ∀ l < 2 * ks.nv.toNat, stSw.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < ksBt.trl_end.toNat, (ksBt.trl[j]?.getD 0#32).toNat = l ^^^ 1)
    (hdec_ks : ∀ d ∈ kittenTrailDecisions ksBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < ksBt.trl_end.toNat ∧ ksBt.trl[i]? = ks.trl[i]? ∧
      ksBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?)
    (hsw0 : stSw.kl[0]? = some uip)
    (hsw_nt : ∀ k, 1 ≤ k → k < stSw.nkl.toNat →
      let l := (stSw.kl[k]?.getD 0#32).toNat
      l < 2 * stSw.nv.toNat ∧ 0 < (stSw.lvlArr[l / 2]?.getD 0#32).toNat ∧
      (stSw.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧ stSw.vals[l]? = some 2#8)
    (hnc_lt : st5.nc.toNat < E.maxCl) (hnkl5_ge2 : 2 ≤ st5.nkl.toNat)
    (hfit : st5.alen.toNat + st5.nkl.toNat ≤ E.acap) (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < st5.alen.toNat, ar7[k]? = st5.arena[k]?)
    (har7_lits : ∀ k < st5.nkl.toNat, ar7[st5.alen.toNat + k]? = st5.kl[k]?)
    (hent_kl5 : kittenSemEntails P ((st5.kl.take st5.nkl.toNat).map BitVec.toNat)) :
    let stM : KittenState :=
      { st5 with
        arena := ar7
        alen := st5.alen + st5.nkl
        clOff := st5.clOff.set st5.nc.toNat st5.alen
        clSz := st5.clSz.set st5.nc.toNat st5.nkl
        nc := st5.nc + 1#32 }
    let stW := kittenWatchStep stM st5.nc (st5.kl[0]?.getD 0#32) (st5.kl[1]?.getD 0#32)
    KittenAnalyzePost E P ks (kittenAssignStep stW uip st5.nc) true := by
  have hm_v := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hst5⟩ := hst5_eq
  have hbt_nv : ksBt.nv = ks.nv := hbtPres.nv.trans hpresSw.nv
  have hsh5 := kittenInv_shapes_at hE hinv5 hmv5
  have hcl5 := kittenInv_clauses_at hE hinv5 hmv5
  have hkl5_len : st5.kl.length = E.effV := hsh5.kl_len
  have hkl5_lt : ∀ k < st5.nkl.toNat, (st5.kl[k]?.getD 0#32).toNat < 2 * st5.nv.toNat := by
    intro k hk; rw [hst5, hbtPres.nkl] at hk; rw [hst5, hbtPres.kl, hbtPres.nv]
    by_cases hk0 : k = 0
    · subst hk0; rw [hsw0, Option.getD_some, hpresSw.nv]; exact huip_lt_k
    · exact (hsw_nt k (by omega) hk).1
  have hkl5_0 : st5.kl[0]?.getD 0#32 = uip := by rw [hst5, hbtPres.kl, hsw0, Option.getD_some]
  have hkl0_lt := hkl5_lt 0 (by omega); have hkl1_lt := hkl5_lt 1 (by omega)
  have hget0 : st5.kl[0]'(by omega) = st5.kl[0]?.getD 0#32 := by
    simp [List.getElem?_eq_getElem (by omega : 0 < st5.kl.length)]
  have hget1 : st5.kl[1]'(by omega) = st5.kl[1]?.getD 0#32 := by
    simp [List.getElem?_eq_getElem (by omega : 1 < st5.kl.length)]
  have hnkl5_le : st5.nkl.toNat ≤ E.effV := hcl5.nkl_le
  obtain ⟨hinvW, hsyncW, w_lvl, w_nv, w_na, w_as, w_te, _, w_inc, _⟩ :=
    kittenAddClause_ge2_preserves hE hinv5 hmv5 hsync5 hnc_lt hnkl5_ge2 (by omega) (by omega) hfit
      har7_len har7_old har7_lits hkl5_lt hent_kl5
  rw [hget0, hget1] at hinvW hsyncW w_lvl w_nv w_na w_as w_te w_inc
  let stM : KittenState :=
    { st5 with
      arena := ar7
      alen := st5.alen + st5.nkl
      clOff := st5.clOff.set st5.nc.toNat st5.alen
      clSz := st5.clSz.set st5.nc.toNat st5.nkl
      nc := st5.nc + 1#32 }
  let stW := kittenWatchStep stM st5.nc (st5.kl[0]?.getD 0#32) (st5.kl[1]?.getD 0#32)
  have hnc_ne : st5.nc ≠ 0xFFFFFFFF#32 := by bv_omega
  have hnc1 : (st5.nc + 1#32).toNat = st5.nc.toNat + 1 := by bv_omega
  have hnc_ltW : st5.nc.toNat < stW.nc.toNat := by
    change st5.nc.toNat < (st5.nc + 1#32).toNat; omega
  have hstW_lits :
      kittenClauseLits stW st5.nc.toNat = (st5.kl.take st5.nkl.toNat).map BitVec.toNat := by
    have hoffW : kittenClauseOff stW st5.nc.toNat = st5.alen.toNat := by
      unfold kittenClauseOff; dsimp only [stW, kittenWatchStep, kittenWatchStep0, stM]
      rw [List.getElem?_set_self (by rw [hsh5.clOff_len]; omega), Option.getD_some]
    have hszW : kittenClauseSize stW st5.nc.toNat = st5.nkl.toNat := by
      unfold kittenClauseSize; dsimp only [stW, kittenWatchStep, kittenWatchStep0, stM]
      rw [List.getElem?_set_self (by rw [hsh5.clSz_len]; omega), Option.getD_some]
    have harW : stW.arena = ar7 := rfl
    unfold kittenClauseLits; rw [hoffW, hszW, harW]; congr 1
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, har7_len, hkl5_len]; omega
    · intro k hk1 _; have hk_n : k < st5.nkl.toNat := by simp [List.length_take] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop]
      have hg := har7_lits k hk_n
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
      exact Option.some.inj hg
  have huip_memW : uip.toNat ∈ kittenClauseLits stW st5.nc.toNat := by
    rw [hstW_lits, List.mem_map]; refine ⟨uip, ?_, rfl⟩
    rw [List.mem_take_iff_getElem]; refine ⟨0, by omega, ?_⟩
    have := hkl5_0; rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at this; exact this
  have hstW_lvl_pos : 0 < stW.lvl.toNat := by rw [w_lvl, hst5, hlvlBt]; exact hjlvl_pos
  have hstW_trl : stW.trl = ksBt.trl := by change st5.trl = ksBt.trl; rw [hst5]
  have hothersW : ∀ x ∈ kittenClauseLits stW st5.nc.toNat, x ≠ uip.toNat →
      ∃ j < stW.trl_end.toNat, (stW.trl[j]?.getD 0#32).toNat = x ^^^ 1 := by
    intro x hx hne; rw [hstW_lits, List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
    rw [List.mem_take_iff_getElem] at hb; obtain ⟨k, hk, rfl⟩ := hb
    have hk_pos : 1 ≤ k := by
      by_cases hk0 : k = 0
      · exfalso; subst hk0; apply hne; have := hkl5_0
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at this; rw [this]
      · omega
    have hswk := hsw_nt k hk_pos (by rw [hst5, hbtPres.nkl] at hk; omega)
    dsimp only at hswk
    have hgetk : (stSw.kl[k]?.getD 0#32).toNat = (st5.kl[k]'(by omega)).toNat := by
      rw [← hbtPres.kl, ← show st5.kl = ksBt.kl by rw [hst5],
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hgetk] at hswk; rw [w_te, show st5.trl_end = ksBt.trl_end by rw [hst5], hstW_trl]
    exact hkl_bt_trl _ (by rw [← hpresSw.nv]; exact hswk.1) hswk.2.2.2
      (by rw [← hpresSw.lvlArr]; exact hswk.2.2.1)
  have huip_ltW : uip.toNat < 2 * stW.nv.toNat := by rw [w_nv, hst5, hbt_nv]; exact huip_lt_k
  have htl_stW := kittenTailEq_trans htl_st5 (kittenTailEq_trans
    (⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
    (kittenTailEq_of_watchStep st5.nc (st5.kl[0]?.getD 0#32) (st5.kl[1]?.getD 0#32)
      hkl0_lt hkl1_lt))
  exact k2a_assign_finish_post hE hinvW hsyncW htl_stW
    (w_nv.trans (by rw [hst5]; exact hbt_nv))
    (w_na.trans (by rw [hst5]; exact hbtPres.nassump.trans hpresSw.nassump))
    (w_as.trans (by rw [hst5]; exact hbtPres.assump.trans hpresSw.assump))
    (w_inc.trans (by rw [hst5]; exact hbtPres.incons.trans hpresSw.incons))
    (by change st5.status = ks.status; rw [hst5]; exact hbtPres.status.trans hpresSw.status)
    (by change st5.neq = ks.neq; rw [hst5]; exact hbtPres.neq.trans hpresSw.neq)
    (by rw [w_lvl, hst5, hlvlBt]) (by rw [w_te, hst5]) hstW_trl
    (by change st5.lvlArr = ksBt.lvlArr; rw [hst5])
    (by change st5.rsn = ksBt.rsn; rw [hst5])
    hj_lt huip_ltW huip_none
    (by change st5.vals[uip.toNat]? = some 0#8; rw [hst5]; exact huip_v0)
    hte_lt_nv (by rw [w_nv, hst5])
    (fun h => by rw [h] at hstW_lvl_pos; simp at hstW_lvl_pos)
    (fun h => absurd h hnc_ne) (Or.inr ⟨hnc_ltW, huip_memW, hothersW⟩)
    hdec_ks hA2_bt (Or.inr hnc_ne)

public theorem k2a_ret5_post {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks st5 stSw ksBt : KittenState}
    (hinv5 : KittenInv E.cap P st5) (hsync5 : KittenTrailSynced st5)
    (htl_st5 : kittenTailEq E.cap ks st5)
    (hbtPres : KittenBtPreserved stSw ksBt) (hpresSw : KittenAnaPreserved ks stSw)
    (hbt_nv : ksBt.nv = ks.nv) (hst5_eq : K2AnaQSt ksBt st5) :
    KittenAnalyzePost E P ks st5 false := by
  obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hst5⟩ := hst5_eq
  exact ⟨hinv5, hsync5, by rw [hst5]; exact hbt_nv, htl_st5,
    by rw [hst5]; exact hbtPres.nassump.trans hpresSw.nassump,
    by rw [hst5]; exact hbtPres.assump.trans hpresSw.assump,
    by rw [hst5]; exact hbtPres.incons.trans hpresSw.incons,
    by rw [hst5]; exact hbtPres.status.trans hpresSw.status,
    by rw [hst5]; exact hbtPres.neq.trans hpresSw.neq,
    fun h => by cases h⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
