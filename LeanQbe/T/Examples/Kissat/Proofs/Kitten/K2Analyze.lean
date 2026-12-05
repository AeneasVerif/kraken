/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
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

private theorem k2_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k2_pull7 (A0 := A1), k2_pull1]

private theorem k2_pull8_end {A0 A1 A2 A3 A4 A5 A6 A7 A8 : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ A8)))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ A7)))))))) := by
  rw [sep_comm A7 A8]; exact k2_pull7 (R := A7)

private theorem k2_pull9_end {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ A9))))))))) =
      (A9 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ A8))))))))) := by
  rw [sep_comm A8 A9]; exact k2_pull8 (R := A8)

@[expose] public def kittenAnalyzeRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units

public theorem k2a_units_to_front (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenAnalyzeRest E kPtr ks =
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
         array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
         array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
         array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
         array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
         array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
         array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
           (kittenInterleave ks.wnext ks.wblit) ⋆
         array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail)) := by
  unfold kittenAnalyzeRest; simp only [sep_assoc]; exact k2_pull8_end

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
  rw [k2_pull9_end]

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
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenSub.oClOff KittenSub.oWLink; grind

public theorem k2a_hdr_set_init (ks : KittenState) (hlen : ks.hdrTail.length = 7) :
    ((((kittenHdrWords ks).set (64 / 4) 1#32).set (68 / 4) 0#32).set
        (80 / 4) 0#32).set (112 / 4) 0#32 =
      kittenHdrWords { ks with
        nkl := 1#32, nana := 0#32, openCnt := 0#32, hdrTail := ks.hdrTail.set 3 0#32 } := by
  rcases ks with ⟨nv, nc, lvl, prop, te, un, inc, qf, ql, qs, qst, tk, tl, al, ac, na, nkl,
    nana, st, ph, op, mv, mo, mc, neq, ht, la, rs, qp, qn, qsa, tr, fl, an, kl, as, vl, wh,
    wn, wb, co, cs, wt, un_, ar⟩
  rcases ht with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [kittenHdrWords]

public theorem k2a_hdr_set_nunits (ks : KittenState) (nu' : BitVec 32)
    (hlen : ks.hdrTail.length = 7) {pk : List (BitVec 32)}
    (h1 : pk = (kittenHdrWords ks).set (116 / 4) nu') :
    pk = kittenHdrWords { ks with hdrTail := ks.hdrTail.set 4 nu' } := by
  subst h1
  rcases ks with ⟨nv, nc, lvl, prop, te, un, inc, qf, ql, qs, qst, tk, tl, al, ac, na, nkl,
    nana, st, ph, op, mv, mo, mc, neq, ht, la, rs, qp, qn, qsa, tr, fl, an, kl, as, vl, wh,
    wn, wb, co, cs, wt, un_, ar⟩
  rcases ht with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [kittenHdrWords]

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
    let ks0 : KittenState :=
      { ks with nkl := 1#32, nana := 0#32, openCnt := 0#32, hdrTail := ks.hdrTail.set 3 0#32 }
    KittenAnaInv E P ks0 ks.trl_end.toNat ∧ KittenAnaPreserved ks ks0 ∧
      kittenTailEq E.cap ks ks0 := by
  intro ks0
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh0 : ks0.ShapesOk E := { hsh with hdrTail_len := by simp [ks0, hsh.hdrTail_len] }
  have hht1 : ks0.hdrTail[1]? = ks.hdrTail[1]? := List.getElem?_set_ne (by decide)
  have hht4 : ks0.hdrTail[4]? = ks.hdrTail[4]? := List.getElem?_set_ne (by decide)
  have hht3 : ks0.hdrTail[3]?.getD 0#32 = 0#32 := by
    dsimp only [ks0]
    rw [List.getElem?_set_self (by rw [hsh.hdrTail_len]; decide), Option.getD_some]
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
    hcl.nassump_le,
    by change (ks0.hdrTail[4]?.getD 0#32).toNat ≤ E.effV; rw [hht4]; exact hcl.nunits_le,
    hlvl_pos, Nat.le_refl _, hcl.cl_wf, hcl.cl_mono,
    fun i hi => by
      change i < (ks0.hdrTail[4]?.getD 0#32).toNat at hi; rw [hht4] at hi
      exact hcl.units_ok i hi,
    by change ks0.hdrTail[1]?.getD 0xFFFFFFFF#32 = _ ∨ _; rw [hht1]; exact hcl.fail_cid_ok,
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
    by change (((ks.kl.take 1).drop 1).map _).Nodup
       have : (ks.kl.take 1).drop 1 = [] := List.drop_eq_nil_of_le (by simp; omega)
       rw [this]; simp,
    by rw [hfilt0]; rfl, fun v hv hnz _ => absurd (hfl_clean v hv) hnz,
    by change ks0.alen.toNat + (ks0.hdrTail[3]?.getD 0#32).toNat ≤ E.acap
       rw [hht3]; simpa using hcl.alen_le,
    fun j hj => by change j < (ks0.hdrTail[3]?.getD 0#32).toNat at hj; rw [hht3] at hj; simp at hj⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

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
    hinv.nv_le, hinv.nc_le, hinv.alen_le, hinv.nassump_le, hinv.nunits_le, hinv.lvl_pos,
    by have := hinv.idx_le; omega, hinv.cl_wf, hinv.cl_mono, hinv.units_ok, hinv.fail_cid_ok,
    hinv.incons_ok, hinv.assump_ok,
    hinv.watches, hinv.assign, hinv.synced, hinv.reasons, hinv.nkl_pos, hinv.nkl_le, hinv.nana_le,
    hinv.ana_nodup, hinv.ana_lt, hinv.flags_seen, hinv.kl_nonTop, hinv.kl_injective,
    hinv.kl_nodup, hop_eq, hinv.seen_in_trl, hinv.nant_le, hinv.ant_ok⟩, ?_⟩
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
     hinv.alen_le, hinv.nassump_le, hinv.nunits_le, hinv.lvl_pos,
     by change idx' ≤ st.trl_end.toNat; have := hinv.idx_le; omega,
     hinv.cl_wf, hinv.cl_mono, hinv.units_ok, hinv.fail_cid_ok, hinv.incons_ok, hinv.assump_ok,
     hinv.watches, kittenBaseAssignOk_cast hinv.assign, hinv.synced,
     hinv.reasons, hinv.nkl_pos, hinv.nkl_le, hinv.nana_le, hinv.ana_nodup, hinv.ana_lt,
     hinv.flags_seen, hinv.kl_nonTop, hinv.kl_injective, hinv.kl_nodup,
     by change (st.openCnt - 1#32).toNat = ((List.range idx').filter fun j =>
          let v := (st.trl[j]?.getD 0#32).toNat / 2
          decide (st.lvlArr[v]?.getD 0#32 = st.lvl ∧
            (st.flags[v]?.getD 0#32 &&& 2#32) ≠ 0#32)).length
        rw [hsub, hop_succ]; omega,
     hinv.seen_in_trl, hinv.nant_le, hinv.ant_ok⟩
  refine ⟨hpos, hinv1, kittenAnaPreserved_frame st,
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun x hx => ?_⟩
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
      l < 2 * stClean.nv.toNat ∧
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
      l < 2 * stSw.nv.toNat ∧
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
    rw [hfr_eq]; exact ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have ⟨hinvSw, hsyncSw⟩ := k1a_inv_of_ana_clean hE hinv hmv hsync hshSw hpres
    (by rw [hfr_eq]; exact hcl.alen_le)
    (by rw [hfr_eq]; exact hcl.nkl_le) (by rw [hfr_eq]; exact hcl.nana_le)
    (by rw [hfr_eq]; exact hcl.flags_clean)
    (by rw [hfr_eq]; exact hcl.nunits_le) (by rw [hfr_eq]; exact hcl.units_ok)
    (by rw [hfr_eq]; exact hcl.fail_cid_ok)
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
  exact ⟨rfl, rfl, htl_fl v hv hvm, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem k2a_setQueue_tail {L : KittenLayout} {ksBt : KittenState}
    {qf ql qs qst : BitVec 32} {qp qn qsa : List (BitVec 32)} :
    kittenTailEq L ksBt
      { ksBt with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                  qprev := qp, qnext := qn, qstampArr := qsa } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

@[expose] public def K2AnaQSt (stSw stQ : KittenState) : Prop :=
  ∃ qf ql qs qst qp qn qsa, stQ =
    { stSw with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                qprev := qp, qnext := qn, qstampArr := qsa }

public theorem k2a_learn_bounds_check {E : KittenSub} {stQ : KittenState} (hE : E.Valid)
    (hacap : stQ.acap.toNat = E.acap) (hnkl : stQ.nkl.toNat ≤ E.effV)
    (hnant : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap) :
    let off := stQ.alen
    let nant := stQ.hdrTail[3]?.getD 0#32
    (off + nant).toNat = off.toNat + nant.toNat ∧
    ((off + nant) + stQ.nkl).toNat = off.toNat + nant.toNat + stQ.nkl.toNat ∧
    (BitVec.ult stQ.acap ((off + nant) + stQ.nkl) = false →
      off.toNat + nant.toNat + stQ.nkl.toNat ≤ E.acap) := by
  intro off nant
  have hm := kittenSub_effV_bounds hE; have hac := kittenSub_acap_bounds hE
  unfold dimacsBound at hac
  have h1 : (off + nant).toNat = off.toNat + nant.toNat := by
    dsimp only [off, nant] at *; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((off + nant) + stQ.nkl).toNat = off.toNat + nant.toNat + stQ.nkl.toNat := by
    dsimp only [off, nant] at *; rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, h2, fun h => ?_⟩
  simp only [BitVec.ult, decide_eq_false_iff_not, not_lt, hacap, h2] at h; exact h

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

public theorem k2a_mtf_pre_learn_inv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stF stSw stQ : KittenState} {uip : BitVec 32} (hE : E.Valid)
    (hinvSw : KittenInv E.cap P stSw) (hmvSw : stSw.max_v = E.mv32)
    (hsyncSw : KittenTrailSynced stSw) (htl_sw : kittenTailEq E.cap ks stSw)
    (hsw_mem :
      ∀ x ∈ uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat,
        x ∈ (stSw.kl.take stSw.nkl.toNat).map BitVec.toNat)
    (hent_uip :
      kittenSemEntails P (uip.toNat :: ((stF.kl.take stF.nkl.toNat).drop 1).map BitVec.toNat))
    (hshQ : stQ.ShapesOk E) (hstQ_eq : K2AnaQSt stSw stQ) :
    KittenInv E.cap P stQ ∧ KittenTrailSynced stQ ∧ kittenTailEq E.cap ks stQ ∧
    kittenSemEntails P ((stQ.kl.take stQ.nkl.toNat).map BitVec.toNat) ∧
    stQ.acap.toNat = E.acap ∧ stQ.max_cl.toNat = E.maxCl := by
  obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ := hstQ_eq
  have hac := kittenSub_acap_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hinvQ : KittenInv E.cap P stQ := by
    rw [hstQ] at hshQ ⊢
    exact k1a_setQueue_preserves_inv hE hinvSw hmvSw
      hshQ.qprev_len hshQ.qnext_len hshQ.qstampArr_len
  have hmvQ : stQ.max_v = E.mv32 := by rw [hstQ]; exact hmvSw
  have hclQ := kittenInv_clauses_at hE hinvQ hmvQ
  have hsyncQ : KittenTrailSynced stQ := by rw [hstQ]; exact hsyncSw
  have htlQ : kittenTailEq E.cap ks stQ := by
    rw [hstQ]
    exact kittenTailEq_trans htl_sw (k2a_setQueue_tail (qf := qf) (ql := ql) (qs := qs)
      (qst := qst) (qp := qp) (qn := qn) (qsa := qsa))
  have hent_klQ : kittenSemEntails P ((stQ.kl.take stQ.nkl.toNat).map BitVec.toNat) := by
    rw [hstQ]; exact kittenSemEntails_subset hsw_mem hent_uip
  have hcaQ : stQ.acap.toNat = E.acap := by
    rw [hclQ.acap_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)]
  have hmcQ : stQ.max_cl.toNat = E.maxCl := by
    rw [hclQ.max_cl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hinvQ, hsyncQ, htlQ, hent_klQ, hcaQ, hmcQ⟩

public theorem k2a_ret_q_post {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stSw stQ : KittenState}
    (hinvQ : KittenInv E.cap P stQ) (hsyncQ : KittenTrailSynced stQ)
    (htlQ : kittenTailEq E.cap ks stQ) (hpresSw : KittenAnaPreserved ks stSw)
    (hstQ_eq : K2AnaQSt stSw stQ) :
    KittenAnalyzePost E P ks stQ false := by
  obtain ⟨qf, ql, qs, qst, qp, qn, qsa, hstQ⟩ := hstQ_eq
  exact ⟨hinvQ, hsyncQ, by rw [hstQ]; exact hpresSw.nv, htlQ,
    by rw [hstQ]; exact hpresSw.nassump, by rw [hstQ]; exact hpresSw.assump,
    by rw [hstQ]; exact hpresSw.incons, by rw [hstQ]; exact hpresSw.status,
    by rw [hstQ]; exact hpresSw.neq, fun h => by cases h⟩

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
      l < 2 * st.nv.toNat ∧
      (st.lvlArr[l / 2]?.getD 0#32).toNat < st.lvl.toNat ∧ st.vals[l]? = some 2#8) ∧
    kittenSemEntails P (uip.toNat :: ((st.kl.take st.nkl.toNat).drop 1).map BitVec.toNat)
  alen_le : st.alen.toNat ≤ E.acap
  nunits_le : (st.hdrTail[4]?.getD 0#32).toNat ≤ E.effV
  units_ok : ∀ i < (st.hdrTail[4]?.getD 0#32).toNat,
    (st.units[i]?.getD 0#32).toNat < st.nc.toNat ∧
    kittenClauseSize st (st.units[i]?.getD 0#32).toNat = 1
  fail_cid_ok : st.hdrTail[1]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
    (st.hdrTail[1]?.getD 0#32).toNat < st.nc.toNat
  nant_le : st.alen.toNat + (st.hdrTail[3]?.getD 0#32).toNat ≤ E.acap
  ant_ok : ∀ j < (st.hdrTail[3]?.getD 0#32).toNat,
    (st.arena[st.alen.toNat + j]?.getD 0#32).toNat < st.nc.toNat

public theorem k2AnaBrkPost_of_uip_ff {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks st : KittenState} {idx : Nat} (hinv : KittenAnaInv E P st idx)
    (hp : KittenAnaPreserved ks st) (htl : kittenTailEq E.cap ks st) :
    K2AnaBrkPost E P ks 0xFFFFFFFF#32 st :=
  ⟨hinv.shapes, hp, htl, hinv.nkl_pos, hinv.nkl_le, hinv.nana_le, hinv.ana_lt, hinv.flags_seen,
   fun h => absurd rfl h, hinv.alen_le, hinv.nunits_le, hinv.units_ok, hinv.fail_cid_ok,
   hinv.nant_le, hinv.ant_ok⟩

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
    k1a_inv_of_ana_clean hE hinv hmv hsync hshF hpresF hBrk.alen_le hnk_mv hna_mv hfl_clean
      hBrk.nunits_le hBrk.units_ok hBrk.fail_cid_ok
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

@[expose] public def K2JlvlInv (stF : KittenState) (ks_lvl jlvl wi i : BitVec 32) : Prop :=
  1 ≤ i.toNat ∧ i.toNat ≤ stF.nkl.toNat ∧ jlvl.toNat < ks_lvl.toNat ∧
  (jlvl = 0#32 → wi = 1#32) ∧
  (0 < jlvl.toNat → 1 ≤ wi.toNat ∧ wi.toNat < i.toNat ∧
    stF.lvlArr[(stF.kl[wi.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl) ∧
  (∀ k, 1 ≤ k → k < i.toNat →
    (stF.lvlArr[(stF.kl[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat)

public theorem k2a_lvl_loop_prep {E : KittenSub} {P : (Nat → Bool) → Prop} {stF : KittenState}
    {ks_lvl jlvl wi i : BitVec 32} (hE : E.Valid) (hinvF : KittenInv E.cap P stF)
    (hmvF : stF.max_v = E.mv32) (hstF_lvl : stF.lvl = ks_lvl)
    (hinvJ : K2JlvlInv stF ks_lvl jlvl wi i) (hi_lt : i.toNat < stF.nkl.toNat)
    (hkl_ntF : ∀ k, 1 ≤ k → k < stF.nkl.toNat →
      let l := (stF.kl[k]?.getD 0#32).toNat
      l < 2 * stF.nv.toNat ∧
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
  obtain ⟨hi1, _, hj_lt, hi_eq0, hi_pos, hall_le⟩ := hinvJ
  have hclF := kittenInv_clauses_at hE hinvF hmvF
  have hm_v := kittenSub_effV_bounds hE; have hnv := hclF.nv_le; have hnkl := hclF.nkl_le
  have hnt := hkl_ntF i.toNat hi1 hi_lt; dsimp only at hnt
  have hkl0_i : stKl0.kl[i.toNat]? = stF.kl[i.toNat]? := List.getElem?_set_ne (by omega)
  have hlv_div : (stKl0.kl[i.toNat]?.getD 0#32 >>> 1).toNat =
      (stF.kl[i.toNat]?.getD 0#32).toNat / 2 := by rw [hkl0_i]; exact (k1_bv32_div2_lt hnt.1).1
  have hi1_add : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
  refine ⟨by omega, hlv_div, by rw [hlv_div]; omega, hi1_add, rfl,
    fun hgt => ⟨by rw [hi1_add]; omega, by rw [hi1_add]; omega,
      by rw [← hstF_lvl]; exact hnt.2.1,
      fun h0 => absurd (congrArg BitVec.toNat h0) (by
        have : (0#32 : BitVec 32).toNat = 0 := rfl; omega),
      fun _ => ⟨hi1, by rw [hi1_add]; omega, rfl⟩,
      fun k hk1 hk_lt => by
        rw [hi1_add] at hk_lt; by_cases hki : k = i.toNat
        · subst hki; exact le_refl _
        · have := hall_le k hk1 (by omega); omega⟩,
    fun hle => ⟨by rw [hi1_add]; omega, by rw [hi1_add]; omega, hj_lt, hi_eq0,
      fun hpos => let ⟨hw1, hw_lt, hw_lvl⟩ := hi_pos hpos
        ⟨hw1, by rw [hi1_add]; omega, hw_lvl⟩,
      fun k hk1 hk_lt => by
        rw [hi1_add] at hk_lt; by_cases hki : k = i.toNat
        · subst hki; exact hle
        · exact hall_le k hk1 (by omega)⟩⟩

public theorem k2a_arena_copy_step_at {stQ : KittenState} {i7 : BitVec 32} {base : Nat}
    {ar7 : List (BitVec 32)} {E : KittenSub} (har7_len : ar7.length = E.acap)
    (hkl_len : stQ.kl.length = E.effV) (hi7_lt : i7.toNat < stQ.nkl.toNat)
    (hnkl_le : stQ.nkl.toNat ≤ E.effV) (hfit : base + stQ.nkl.toNat ≤ E.acap)
    (hi7_1 : (i7 + 1#32).toNat = i7.toNat + 1)
    (har7_old : ∀ k < base, ar7[k]? = stQ.arena[k]?)
    (har7_lits : ∀ k < i7.toNat, ar7[base + k]? = stQ.kl[k]?) :
    let ar7' := ar7.set (base + i7.toNat) (stQ.kl[i7.toNat]?.getD 0#32)
    (i7 + 1#32).toNat ≤ stQ.nkl.toNat ∧ ar7'.length = E.acap ∧
    (∀ k < base, ar7'[k]? = stQ.arena[k]?) ∧
    (∀ k < (i7 + 1#32).toNat, ar7'[base + k]? = stQ.kl[k]?) := by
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
      let hk := hinv1.kl_nonTop i hi1 hi2; ⟨hk.1, hk.2.2.1, hk.2.2.2⟩,
      by rw [huip_eq]; exact hent_hit⟩,
    hinv1.alen_le, hinv1.nunits_le, hinv1.units_ok, hinv1.fail_cid_ok,
    hinv1.nant_le, hinv1.ant_ok⟩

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
    kitten_falsified_to_trail hinv.assign hsync (hwf.2.1 l hl) (hconfl_fals l hl)⟩

public theorem k2a_kl_take1_eq {st5 ksBt stSw : KittenState} {nkl uip : BitVec 32}
    (hst5 : st5.kl = ksBt.kl ∧ st5.nkl = ksBt.nkl) (hkl : ksBt.kl = stSw.kl)
    (hnkl : ksBt.nkl = nkl) (hnkl1 : nkl = 1#32) (hsw0 : stSw.kl[0]? = some uip) :
    (st5.kl.take st5.nkl.toNat).map BitVec.toNat = [uip.toNat] := by
  rw [hst5.1, hst5.2, hkl, hnkl, hnkl1]
  change (stSw.kl.take 1).map BitVec.toNat = [uip.toNat]
  rw [List.take_add_one, List.take_zero, List.nil_append, hsw0, Option.toList_some]; rfl

private theorem k2a_bit_of_lt {x : BitVec 32} {k i : Nat} (hx : x.toNat < 2 ^ k) (hk : k ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

private theorem k2a_cl_sz_bits {nkl enc_na : BitVec 32}
    (hnkl : nkl.toNat ≤ 8192) (henc : enc_na.toNat ≤ 0xFFFF) :
    let w := nkl ||| 0x4000#32 ||| (enc_na <<< 16#32)
    w &&& 0x3FFF#32 = nkl ∧ w &&& 0x8000#32 = 0#32 ∧ w &&& 0x4000#32 ≠ 0#32 ∧
    (w >>> 16).toNat = enc_na.toNat := by
  intro w
  have hnkl14 : nkl.toNat < 2 ^ 14 := by omega
  have henc16 : enc_na.toNat < 2 ^ 16 := by omega
  have h_3fff : ∀ j : Fin 32, (0x3FFF#32 : BitVec 32).getLsbD j.1 = decide (j.1 < 14) := by
    decide
  have h_4000 : ∀ j : Fin 32, (0x4000#32 : BitVec 32).getLsbD j.1 = decide (j.1 = 14) := by
    decide
  have h_8000 : ∀ j : Fin 32, (0x8000#32 : BitVec 32).getLsbD j.1 = decide (j.1 = 15) := by
    decide
  have h_shl : ∀ i, (enc_na <<< 16#32).getLsbD i =
      (decide (i < 32) && !decide (i < 16) && enc_na.getLsbD (i - 16)) := by
    intro i; simp [BitVec.getLsbD_shiftLeft]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [w, BitVec.getLsbD_and, BitVec.getLsbD_or, h_3fff ⟨i, hi⟩, h_4000 ⟨i, hi⟩, h_shl i]
    by_cases h14 : i < 14
    · have h16 : i < 16 := by omega
      have h14' : i ≠ 14 := by omega
      simp [h14, h14', h16]
    · simp only [h14, decide_false, Bool.and_false]
      exact (k2a_bit_of_lt hnkl14 (by omega)).symm
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [w, BitVec.getLsbD_and, BitVec.getLsbD_or, h_8000 ⟨i, hi⟩, h_4000 ⟨i, hi⟩,
      h_shl i, BitVec.getLsbD_zero]
    by_cases h15 : i = 15
    · subst h15
      have hn15 : nkl[15] = false := by
        rw [← BitVec.getLsbD_eq_getElem]; exact k2a_bit_of_lt hnkl14 (by omega)
      simp [hn15]
    · simp [h15]
  · intro h
    have h14 := congrArg (·.getLsbD 14) h
    simp [w] at h14
  · suffices w >>> 16 = enc_na by rw [this]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [w, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, h_shl]
    by_cases h16 : i < 16
    · have hi32 : 16 + i < 32 := by omega
      have hn16 : nkl[16 + i] = false := by
        rw [← BitVec.getLsbD_eq_getElem]; exact k2a_bit_of_lt hnkl14 (by omega)
      have hc16 : (0x4000#32 : BitVec 32)[16 + i] = false := by
        rw [← BitVec.getLsbD_eq_getElem, h_4000 ⟨16 + i, hi32⟩]; simp; omega
      simp [hi32, hn16, hc16, show ¬ (16 + i < 16) by omega]
    · simp only [show ¬ 16 + i < 32 by omega, decide_false, Bool.false_and,
        BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ 16 + i), Bool.or_false]
      exact (k2a_bit_of_lt henc16 (by omega : 16 ≤ i)).symm

public theorem k2a_learn_clause_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stQ : KittenState} {ar7 : List (BitVec 32)} {enc_na tk' : BitVec 32}
    (hE : E.Valid) (hinvQ : KittenInv E.cap P stQ) (hmvQ : stQ.max_v = E.mv32)
    (hsyncQ : KittenTrailSynced stQ) (htlQ : kittenTailEq E.cap ks stQ)
    (hnc_lt : stQ.nc.toNat < E.maxCl) (hnkl_pos : 1 ≤ stQ.nkl.toNat)
    (hnant_le : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hant_ok : ∀ j < (stQ.hdrTail[3]?.getD 0#32).toNat,
      (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat)
    (hfit : stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + stQ.nkl.toNat ≤ E.acap)
    (har7_len : ar7.length = E.acap)
    (har7_old : ∀ k < stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat,
      ar7[k]? = stQ.arena[k]?)
    (har7_lits : ∀ k < stQ.nkl.toNat,
      ar7[stQ.alen.toNat + (stQ.hdrTail[3]?.getD 0#32).toNat + k]? = stQ.kl[k]?)
    (hkl_lt : ∀ k < stQ.nkl.toNat, (stQ.kl[k]?.getD 0#32).toNat < 2 * stQ.nv.toNat)
    (hent : kittenSemEntails P ((stQ.kl.take stQ.nkl.toNat).map BitVec.toNat))
    (henc_le : enc_na.toNat ≤ (stQ.hdrTail[3]?.getD 0#32).toNat)
    (henc_16 : enc_na.toNat ≤ 0xFFFF) :
    let nant := stQ.hdrTail[3]?.getD 0#32
    let l_off := stQ.alen + nant
    let stL : KittenState :=
      { stQ with
        arena := ar7
        alen := l_off + stQ.nkl
        clOff := stQ.clOff.set stQ.nc.toNat l_off
        clSz := stQ.clSz.set stQ.nc.toNat (stQ.nkl ||| 0x4000#32 ||| (enc_na <<< 16#32))
        nc := stQ.nc + 1#32
        ticks := tk' }
    KittenInv E.cap P stL ∧ KittenTrailSynced stL ∧ stL.ShapesOk E ∧
    kittenTailEq E.cap ks stL ∧ stQ.nc.toNat < stL.nc.toNat ∧
    kittenClauseOff stL stQ.nc.toNat = l_off.toNat ∧
    kittenClauseSize stL stQ.nc.toNat = stQ.nkl.toNat ∧
    kittenClauseLits stL stQ.nc.toNat = (stQ.kl.take stQ.nkl.toNat).map BitVec.toNat := by
  intro nant l_off stL
  have hm := kittenSub_effV_bounds hE; have hmc := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hshQ := kittenInv_shapes_at hE hinvQ hmvQ; have hclQ := kittenInv_clauses_at hE hinvQ hmvQ
  have hnan' : stQ.alen.toNat + nant.toNat ≤ E.acap := hnant_le
  have hfit' : stQ.alen.toNat + nant.toNat + stQ.nkl.toNat ≤ E.acap := hfit
  have henc' : enc_na.toNat ≤ nant.toNat := henc_le
  have hant' : ∀ j < nant.toNat, (stQ.arena[stQ.alen.toNat + j]?.getD 0#32).toNat < stQ.nc.toNat :=
    hant_ok
  have hold' : ∀ k < stQ.alen.toNat + nant.toNat, ar7[k]? = stQ.arena[k]? := har7_old
  have hlits' : ∀ k < stQ.nkl.toNat, ar7[stQ.alen.toNat + nant.toNat + k]? = stQ.kl[k]? :=
    har7_lits
  have hnc1 : (stQ.nc + 1#32).toNat = stQ.nc.toNat + 1 := by bv_omega
  have hl_off : l_off.toNat = stQ.alen.toNat + nant.toNat := by
    dsimp only [l_off, nant] at *; unfold dimacsBound at hac
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hal1 : (l_off + stQ.nkl).toNat = stQ.alen.toNat + nant.toNat + stQ.nkl.toNat := by
    dsimp only [l_off, nant] at *; unfold dimacsBound at hac
    rw [BitVec.toNat_add, hl_off, Nat.mod_eq_of_lt (by omega)]
  have hnkl_8k : stQ.nkl.toNat ≤ 8192 := by have := hclQ.nkl_le; omega
  obtain ⟨hsz_m, hsz_c, hsz_l, hsz_ant⟩ := k2a_cl_sz_bits hnkl_8k henc_16
  have hshL : stL.ShapesOk E :=
    { hshQ with
      clOff_len := by simp [stL, hshQ.clOff_len]
      clSz_len := by simp [stL, hshQ.clSz_len]
      arena_len := har7_len }
  have hcl_old : ∀ c < stQ.nc.toNat, kittenClauseOff stL c = kittenClauseOff stQ c ∧
      kittenClauseSize stL c = kittenClauseSize stQ c ∧
      kittenClauseLits stL c = kittenClauseLits stQ c := fun c hc => by
    have hoff : kittenClauseOff stL c = kittenClauseOff stQ c := by
      unfold kittenClauseOff; dsimp only [stL]; rw [List.getElem?_set_ne (by omega)]
    have hszc : kittenClauseSize stL c = kittenClauseSize stQ c := by
      unfold kittenClauseSize; dsimp only [stL]; rw [List.getElem?_set_ne (by omega)]
    have hwf := hclQ.cl_wf c hc
    refine ⟨hoff, hszc, by
      unfold kittenClauseLits; rw [hoff, hszc]; dsimp only [stL]; congr 1
      apply List.ext_getElem
        (by simp [List.length_take, List.length_drop, har7_len, hshQ.arena_len])
      intro k hk1 _
      have hk_sz : k < kittenClauseSize stQ c := by simp [List.length_take] at hk1; omega
      have := hclQ.alen_le; have := hshQ.arena_len
      simp only [List.getElem_take, List.getElem_drop]
      have hg := hold' (kittenClauseOff stQ c + k) (by have := hwf.1; omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
      exact Option.some.inj hg⟩
  have hnew_off : kittenClauseOff stL stQ.nc.toNat = l_off.toNat := by
    unfold kittenClauseOff; dsimp only [stL]
    rw [List.getElem?_set_self (by rw [hshQ.clOff_len]; exact hnc_lt), Option.getD_some]
  have hnew_sz : kittenClauseSize stL stQ.nc.toNat = stQ.nkl.toNat := by
    unfold kittenClauseSize; dsimp only [stL]
    rw [List.getElem?_set_self (by rw [hshQ.clSz_len]; exact hnc_lt), Option.getD_some, hsz_m]
  have hnew_lits :
      kittenClauseLits stL stQ.nc.toNat = (stQ.kl.take stQ.nkl.toNat).map BitVec.toNat := by
    unfold kittenClauseLits; rw [hnew_off, hnew_sz, hl_off]; dsimp only [stL]; congr 1
    have h1 := hclQ.nkl_le; have h2 := hclQ.nv_le
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, har7_len, hshQ.kl_len]; omega
    · intro k hk1 _; have hk_n : k < stQ.nkl.toNat := by simp [List.length_take] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop]
      have hg := hlits' k hk_n
      have hlen_kl : k < stQ.kl.length := by rw [hshQ.kl_len]; omega
      have hlen_ar : stQ.alen.toNat + nant.toNat + k < ar7.length := by rw [har7_len]; omega
      rw [List.getElem?_eq_getElem hlen_ar, List.getElem?_eq_getElem hlen_kl] at hg
      exact Option.some.inj hg
  have hclL : KittenClausesOk E P stL := by
    refine ⟨hclQ.acap_eq, hclQ.max_v_eq, hclQ.max_orig_eq, hclQ.max_cl_eq, hclQ.nv_le,
      by dsimp only [stL]; rw [hnc1]; omega, by dsimp only [stL]; rw [hal1]; exact hfit,
      hclQ.nassump_le, hclQ.nkl_le, hclQ.nana_le, hclQ.nunits_le,
      fun cid hc => ?_, fun c1 c2 h12 h2 => ?_, fun i hi => ?_, ?_,
      hclQ.incons_ok, hclQ.assump_ok, hclQ.flags_clean⟩
    · dsimp only [stL] at hc ⊢; rw [hnc1] at hc; rw [hal1]
      by_cases hcid : cid = stQ.nc.toNat
      · subst hcid; rw [hnew_off, hnew_sz, hnew_lits, hl_off]
        let szW := stQ.nkl ||| 0x4000#32 ||| (enc_na <<< 16#32)
        have hcs_self : (stQ.clSz.set stQ.nc.toNat szW)[stQ.nc.toNat]?.getD 0#32 = szW := by
          rw [List.getElem?_set_self (by rw [hshQ.clSz_len]; exact hnc_lt), Option.getD_some]
        refine ⟨Nat.le_refl _, fun l hl => ?_, hent, by rw [hcs_self]; exact hsz_c, fun _ => ?_⟩
        · rw [List.mem_map] at hl; obtain ⟨b, hb, rfl⟩ := hl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
          have hj_n : j < stQ.nkl.toNat := by simp [List.length_take] at hj; omega
          have hkj := hkl_lt j hj_n; simp only [List.getElem_take]
          rwa [List.getElem?_eq_getElem (by rw [hshQ.kl_len]; have := hclQ.nkl_le; omega),
            Option.getD_some] at hkj
        · rw [hcs_self, hsz_ant]
          refine ⟨by omega, fun c1 hc1 => ?_, fun j hj => ?_⟩
          · obtain ⟨ho1, hs1, _⟩ := hcl_old c1 hc1; rw [ho1, hs1]
            have := (hclQ.cl_wf c1 hc1).1; omega
          · have hg := hold' (stQ.alen.toNat + nant.toNat - enc_na.toNat + j) (by omega)
            have hidx_eq : stQ.alen.toNat + nant.toNat - enc_na.toNat + j =
                stQ.alen.toNat + (nant.toNat - enc_na.toNat + j) := by omega
            rw [hidx_eq] at hg ⊢; rw [hg]
            have ha := hant' (nant.toNat - enc_na.toNat + j) (by omega); omega
      · obtain ⟨ho, hs, hl⟩ := hcl_old cid (by omega); rw [ho, hs, hl]
        have hw := hclQ.cl_wf cid (by omega)
        have hcs_ne : (stQ.clSz.set stQ.nc.toNat
            (stQ.nkl ||| 0x4000#32 ||| (enc_na <<< 16#32)))[cid]?.getD 0#32 =
            stQ.clSz[cid]?.getD 0#32 := by
          rw [List.getElem?_set_ne (by omega)]
        refine ⟨by omega, hw.2.1, hw.2.2.1, by rw [hcs_ne]; exact hw.2.2.2.1, fun hlr => ?_⟩
        rw [hcs_ne] at hlr ⊢
        obtain ⟨hna_le, hna_prev, hna_ant⟩ := hw.2.2.2.2 hlr
        refine ⟨hna_le, fun c1 hc1 => ?_, fun j hj => ?_⟩
        · obtain ⟨ho1, hs1, _⟩ := hcl_old c1 (by omega); rw [ho1, hs1]; exact hna_prev c1 hc1
        · have := hclQ.alen_le; rw [har7_old _ (by have := hw.1; omega)]; exact hna_ant j hj
    · dsimp only [stL] at h2; rw [hnc1] at h2
      have ho1 := hcl_old c1 (by omega); rw [ho1.1, ho1.2.1]
      by_cases h2e : c2 = stQ.nc.toNat
      · subst h2e; rw [hnew_off, hl_off]; have := (hclQ.cl_wf c1 (by omega)).1; omega
      · rw [(hcl_old c2 (by omega)).1]; exact hclQ.cl_mono c1 c2 h12 (by omega)
    · obtain ⟨hu_nc, hu_sz⟩ := hclQ.units_ok i hi
      refine ⟨by dsimp only [stL]; rw [hnc1]; omega, by rw [(hcl_old _ hu_nc).2.1]; exact hu_sz⟩
    · rcases hclQ.fail_cid_ok with hf | hf
      · exact Or.inl hf
      · exact Or.inr (by dsimp only [stL]; rw [hnc1]; omega)
  have hwL : KittenWatchesOk stL := by
    obtain ⟨chains, wslot, hlen, hnd, hwsum, hwc, hbnd⟩ := hinvQ.watches
    refine ⟨chains, fun w => if w / 2 < stQ.nc.toNat then wslot w else w % 2, hlen, hnd, ?_, hwc,
      fun l hl w hw => ?_⟩
    · intro cid hcid; dsimp only [stL] at hcid; rw [hnc1] at hcid
      by_cases hco : cid < stQ.nc.toNat
      · have h20 : (2 * cid) / 2 = cid := by omega
        have h21 : (2 * cid + 1) / 2 = cid := by omega
        simp only [h20, h21, hco, ↓reduceIte]; exact hwsum cid hco
      · have h20 : (2 * cid) / 2 = cid := by omega
        have h21 : (2 * cid + 1) / 2 = cid := by omega
        simp only [h20, h21, hco, ↓reduceIte]; omega
    · obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hbnd l hl w hw
      have hcid : w / 2 < stQ.nc.toNat := by omega
      have hws_eq : (if w / 2 < stQ.nc.toNat then wslot w else w % 2) = wslot w := by
        simp [hcid]
      have hws_lt : wslot w < 2 := by
        have hs := hwsum (w / 2) hcid
        rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
        · rw [show 2 * (w / 2) = w by omega] at hs; omega
        · rw [show 2 * (w / 2) + 1 = w by omega] at hs; omega
      have ho := hcl_old (w / 2) hcid; have hwf := hclQ.cl_wf (w / 2) hcid
      have har_get : ∀ d < 2, stL.arena[kittenClauseOff stQ (w / 2) + d]? =
          stQ.arena[kittenClauseOff stQ (w / 2) + d]? := fun d hd => by
        dsimp only [stL]; exact har7_old _ (by have := hwf.1; omega)
      dsimp only; rw [hws_eq]
      refine ⟨by dsimp only [stL]; rw [hnc1]; omega, by rw [ho.2.1]; exact hw2,
        by rw [ho.1, har_get (wslot w) hws_lt]; exact hw3,
        hw4, by change (stQ.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat ∈
          kittenClauseLits stL (w / 2); rw [ho.2.2]; exact hw5,
        by rw [ho.2.1]; exact hw6, fun h2 => by
          rw [ho.2.1] at h2
          change (stQ.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = _
          rw [ho.1, har_get (wslot w ^^^ 1) (by
            rcases (show wslot w = 0 ∨ wslot w = 1 by omega) with h | h <;> simp [h])]
          exact hw7 h2⟩
  have hreL : KittenReasonOk stL := fun i hi => by
    rcases hinvQ.reasons i hi with hnone | ⟨hr_lt, hmem, hoth⟩
    · exact Or.inl hnone
    · right; rw [(hcl_old _ hr_lt).2.2]; dsimp only [stL]; rw [hnc1]
      exact ⟨by omega, hmem, hoth⟩
  have htl_stL := kittenTailEq_trans htlQ
    ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact ⟨kittenInv_of_sub hE hshL hclL hwL (kittenBaseAssignOk_cast hinvQ.assign) hreL,
    hsyncQ, hshL, htl_stL, by dsimp only [stL]; rw [hnc1]; omega, hnew_off, hnew_sz, hnew_lits⟩

public theorem k2a_bt_uip_ready {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stL stBt : KittenState} {uip jlvl : BitVec 32} (hE : E.Valid)
    (hbtPost : KittenBacktrackPost E P stL stBt jlvl) (hmvBt : stBt.max_v = E.mv32)
    (hinvL : KittenInv E.cap P stL) (hsyncL : KittenTrailSynced stL)
    (hstL_nv : stL.nv = ks.nv) (hstL_te : stL.trl_end = ks.trl_end)
    (hstL_trl : stL.trl = ks.trl) (hstL_la : stL.lvlArr = ks.lvlArr)
    (hstL_rsn : stL.rsn = ks.rsn)
    (hj_lt : jlvl.toNat < ks.lvl.toNat) (huip_lt_k : uip.toNat < 2 * ks.nv.toNat)
    (huip_lvl : ks.lvlArr[uip.toNat / 2]?.getD 0#32 = ks.lvl) :
    stBt.vals[uip.toNat]? = some 0#8 ∧
    (¬ ∃ i < stBt.trl_end.toNat, (stBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2) ∧
    stBt.trl_end.toNat < stBt.nv.toNat ∧
    (∀ d ∈ kittenTrailDecisions stBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat) ∧
    (∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < stBt.trl_end.toNat ∧ stBt.trl[i]? = ks.trl[i]? ∧
      stBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?) ∧
    (∀ l < 2 * ks.nv.toNat, stL.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < stBt.trl_end.toNat, (stBt.trl[j]?.getD 0#32).toNat = l ^^^ 1) := by
  have hshBt := kittenInv_shapes_at hE hbtPost.inv hmvBt
  have hbt_nv : stBt.nv = stL.nv := hbtPost.pres.nv
  have hno_uip : ¬ ∃ i < stBt.trl_end.toNat,
      (stBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2 := by
    rintro ⟨i, hi, hiv⟩
    have hk := (hbtPost.kept i hi).2.2
    have hlk := hbtPost.pres.lvlArr_kept i hi
    rw [hiv] at hk hlk; rw [hlk, hstL_la, huip_lvl] at hk; omega
  have huip_v0 : stBt.vals[uip.toNat]? = some 0#8 := by
    have hlt_bt : uip.toNat < 2 * stBt.nv.toNat := by rw [hbt_nv, hstL_nv]; exact huip_lt_k
    have hgd0 : stBt.vals[uip.toNat]?.getD 0#8 = 0#8 := by
      by_cases hz : stBt.vals[uip.toNat]?.getD 0#8 = 0#8
      · exact hz
      · exact absurd ((hbtPost.inv.assign.vals_nz_iff_trl uip.toNat hlt_bt).mp hz) hno_uip
    have hlen_v : uip.toNat < stBt.vals.length := by
      rw [hshBt.vals_len]; have := (kittenInv_clauses_at hE hbtPost.inv hmvBt).nv_le; omega
    rw [List.getElem?_eq_getElem hlen_v, Option.getD_some] at hgd0
    rw [List.getElem?_eq_getElem hlen_v, hgd0]
  have hte_lt_nv : stBt.trl_end.toNat < stBt.nv.toNat := by
    have huip_v_nz : stL.vals[2 * (uip.toNat / 2)]?.getD 0#8 ≠ 0#8 := by
      intro hz0
      have hu0 := (hinvL.assign.unass_lvl_zero (uip.toNat / 2)
        (by rw [hstL_nv]; omega) hz0).1
      rw [hstL_la, huip_lvl] at hu0; rw [hu0] at hj_lt
      have hj0 : (0#32 : BitVec 32).toNat = 0 := rfl; omega
    obtain ⟨i_u, hi_u, hiu_eq⟩ := (hinvL.assign.vals_nz_iff_trl (2 * (uip.toNat / 2))
      (by rw [hstL_nv]; omega)).mp huip_v_nz
    have hiu_div : (stL.trl[i_u]?.getD 0#32).toNat / 2 = uip.toNat / 2 := by omega
    have hnot_iu : ¬ i_u < stBt.trl_end.toNat := by
      intro hlt; refine hno_uip ⟨i_u, hlt, ?_⟩
      rw [(hbtPost.kept i_u hlt).1]; exact hiu_div
    have hte_le_nv : stL.trl_end.toNat ≤ stL.nv.toNat := hinvL.assign.trl_end_le
    rw [hbt_nv]; omega
  have hdec_ks : ∀ d ∈ kittenTrailDecisions stBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat := by
    intro d hd
    have hmvL : stL.max_v = E.mv32 := hbtPost.pres.max_v.symm.trans hmvBt
    have hshL := kittenInv_shapes_at hE hinvL hmvL
    have hclL := kittenInv_clauses_at hE hinvL hmvL
    have hlen_bt : stBt.trl_end.toNat ≤ stBt.trl.length := by
      rw [hshBt.trl_len]; have := (kittenInv_clauses_at hE hbtPost.inv hmvBt).nv_le
      have := hbtPost.inv.assign.trl_end_le; omega
    have hlen_k : ks.trl_end.toNat ≤ ks.trl.length := by
      rw [← hstL_trl, ← hstL_te, hshL.trl_len]
      have := hinvL.assign.trl_end_le; have := hclL.nv_le; omega
    obtain ⟨i, hi_bt, htr_bt, hpos_bt, hrs_bt⟩ :=
      (kitten_mem_trailDecisions_iff hlen_bt).mp hd
    obtain ⟨htr_k, hrs_k, hlv_le⟩ := hbtPost.kept i hi_bt
    have hlk := hbtPost.pres.lvlArr_kept i hi_bt
    rw [htr_bt] at hrs_k hlk hlv_le
    have h_ks_eq : (ks.trl[i]?.getD 0#32).toNat = d := by rw [← hstL_trl, ← htr_k]; exact htr_bt
    rw [hstL_rsn] at hrs_k; rw [hstL_la] at hlk
    have hi_k : i < ks.trl_end.toNat := by
      rw [← hstL_te]; exact Nat.lt_of_lt_of_le hi_bt hbtPost.te_le
    have hpos_k : 0 < (ks.lvlArr[d / 2]?.getD 0#32).toNat := by
      rw [← hlk]; exact hpos_bt
    have hrs_k' : ks.rsn[d / 2]?.getD 0#32 = 0xFFFFFFFF#32 := by
      rw [← hrs_k]; exact hrs_bt
    refine ⟨i, hi_k, h_ks_eq, (kitten_mem_trailDecisions_iff hlen_k).mpr
      ⟨i, hi_k, h_ks_eq, hpos_k, hrs_k'⟩, by rw [← hlk]; exact hlv_le⟩
  have hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < stBt.trl_end.toNat ∧ stBt.trl[i]? = ks.trl[i]? ∧
      stBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? := by
    intro i hi hlv
    have hi_bt := hbtPost.below_kept i (by rwa [hstL_te]) (by rw [hstL_la, hstL_trl]; exact hlv)
    have htr_bt := (hbtPost.kept i hi_bt).1
    have hlk := hbtPost.pres.lvlArr_kept i hi_bt
    rw [htr_bt, hstL_trl, hstL_la] at hlk
    exact ⟨hi_bt, htr_bt.trans (by rw [hstL_trl]), hlk⟩
  have hkl_bt_trl : ∀ l < 2 * ks.nv.toNat, stL.vals[l]? = some 2#8 →
      (ks.lvlArr[l / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      ∃ j < stBt.trl_end.toNat, (stBt.trl[j]?.getD 0#32).toNat = l ^^^ 1 := by
    intro l hl hfals hlv
    obtain ⟨j, hjL, hjeq⟩ := kitten_falsified_to_trail hinvL.assign hsyncL
      (by rw [hstL_nv]; exact hl) hfals
    have hj_k : j < ks.trl_end.toNat := by rwa [← hstL_te]
    have hj_lv : (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat := by
      rwa [← hstL_trl, hjeq, k1a_xor1_div2]
    obtain ⟨hj_bt, hj_tr, _⟩ := hA2_bt j hj_k hj_lv
    exact ⟨j, hj_bt, by rw [hj_tr, ← hstL_trl, hjeq]⟩
  exact ⟨huip_v0, hno_uip, hte_lt_nv, hdec_ks, hA2_bt, hkl_bt_trl⟩

public theorem k2a_add_unit_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stBt : KittenState} {old_nc : BitVec 32} (hE : E.Valid)
    (hinvBt : KittenInv E.cap P stBt) (hmvBt : stBt.max_v = E.mv32)
    (hsyncBt : KittenTrailSynced stBt) (htl_bt : kittenTailEq E.cap ks stBt)
    (hnc_lt : old_nc.toNat < stBt.nc.toNat) (hsz1 : kittenClauseSize stBt old_nc.toNat = 1) :
    let nu := stBt.hdrTail[4]?.getD 0#32
    let stU : KittenState :=
      if nu.toNat < E.effV then
        { stBt with units := stBt.units.set nu.toNat old_nc,
                    hdrTail := stBt.hdrTail.set 4 (nu + 1#32) }
      else stBt
    KittenInv E.cap P stU ∧ KittenTrailSynced stU ∧ stU.ShapesOk E ∧
    kittenTailEq E.cap ks stU ∧ old_nc.toNat < stU.nc.toNat ∧
    stU.lvl = stBt.lvl ∧ stU.nv = stBt.nv ∧ stU.trl_end = stBt.trl_end ∧
    stU.trl = stBt.trl ∧ stU.lvlArr = stBt.lvlArr ∧ stU.rsn = stBt.rsn ∧
    stU.vals = stBt.vals ∧ stU.nassump = stBt.nassump ∧ stU.assump = stBt.assump ∧
    stU.incons = stBt.incons ∧ stU.status = stBt.status ∧ stU.neq = stBt.neq ∧
    kittenClauseLits stU old_nc.toNat = kittenClauseLits stBt old_nc.toNat := by
  intro nu stU
  have hm := kittenSub_effV_bounds hE
  have hshBt := kittenInv_shapes_at hE hinvBt hmvBt
  have hclBt := kittenInv_clauses_at hE hinvBt hmvBt
  by_cases hnu : nu.toNat < E.effV
  · have hstU : stU = { stBt with units := stBt.units.set nu.toNat old_nc,
                                  hdrTail := stBt.hdrTail.set 4 (nu + 1#32) } := by
      dsimp only [stU]; simp [hnu]
    have hnu1 : (nu + 1#32).toNat = nu.toNat + 1 := by bv_omega
    have hshU : stU.ShapesOk E := by
      rw [hstU]
      exact { hshBt with
              units_len := by simp [hshBt.units_len]
              hdrTail_len := by simp [hshBt.hdrTail_len] }
    have hnu_ht : (stBt.hdrTail.set 4 (nu + 1#32))[4]?.getD 0#32 = nu + 1#32 := by
      rw [List.getElem?_set_self (by rw [hshBt.hdrTail_len]; decide), Option.getD_some]
    have hfc_ht : (stBt.hdrTail.set 4 (nu + 1#32))[1]?.getD 0xFFFFFFFF#32 =
        stBt.hdrTail[1]?.getD 0xFFFFFFFF#32 := by
      rw [List.getElem?_set_ne (by decide : (4 : Nat) ≠ 1)]
    have hfc_ht0 : (stBt.hdrTail.set 4 (nu + 1#32))[1]?.getD 0#32 =
        stBt.hdrTail[1]?.getD 0#32 := by rw [List.getElem?_set_ne (by decide : (4 : Nat) ≠ 1)]
    have hclU : KittenClausesOk E P stU := by
      rw [hstU]
      refine ⟨hclBt.acap_eq, hclBt.max_v_eq, hclBt.max_orig_eq, hclBt.max_cl_eq, hclBt.nv_le,
        hclBt.nc_le, hclBt.alen_le, hclBt.nassump_le, hclBt.nkl_le, hclBt.nana_le,
        by dsimp only; rw [hnu_ht, hnu1]; omega, hclBt.cl_wf, hclBt.cl_mono, fun i hi => ?_, ?_,
        hclBt.incons_ok, hclBt.assump_ok, hclBt.flags_clean⟩
      · dsimp only at hi ⊢; rw [hnu_ht, hnu1] at hi
        by_cases hiu : i = nu.toNat
        · subst hiu
          rw [List.getElem?_set_self (by rw [hshBt.units_len]; exact hnu), Option.getD_some]
          exact ⟨hnc_lt, hsz1⟩
        · rw [List.getElem?_set_ne (show nu.toNat ≠ i by omega)]
          exact hclBt.units_ok i (by change i < nu.toNat; omega)
      · dsimp only; rw [hfc_ht, hfc_ht0]; exact hclBt.fail_cid_ok
    have htlU : kittenTailEq E.cap ks stU := by
      rw [hstU]
      exact kittenTailEq_trans htl_bt
        ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hsyncU : KittenTrailSynced stU := by rw [hstU]; exact hsyncBt
    have hwU : KittenWatchesOk stU := by rw [hstU]; exact hinvBt.watches
    have hbaU : KittenBaseAssignOk P stU := by
      rw [hstU]; exact kittenBaseAssignOk_cast hinvBt.assign
    have hreU : KittenReasonOk stU := by rw [hstU]; exact hinvBt.reasons
    refine ⟨kittenInv_of_sub hE hshU hclU hwU hbaU hreU, hsyncU, hshU, htlU,
      by rw [hstU]; exact hnc_lt, by rw [hstU], by rw [hstU], by rw [hstU], by rw [hstU],
      by rw [hstU], by rw [hstU], by rw [hstU], by rw [hstU], by rw [hstU], by rw [hstU],
      by rw [hstU], by rw [hstU], by rw [hstU]; rfl⟩
  · have hstU : stU = stBt := by dsimp only [stU]; simp [hnu]
    rw [hstU]
    exact ⟨hinvBt, hsyncBt, hshBt, htl_bt, hnc_lt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

public theorem k2a_watch_wtail_pre {E : KittenSub} {P : (Nat → Bool) → Prop}
    {stQ stBt : KittenState} {old_nc l w : BitVec 32} (hE : E.Valid)
    (hinvQ : KittenInv E.cap P stQ) (_hmvQ : stQ.max_v = E.mv32) (hncQ : stQ.nc = old_nc)
    (hnc_lt : old_nc.toNat < E.maxCl) (hwt : stBt.wtail = stQ.wtail)
    (hl_lt : l.toNat < 2 * stQ.nv.toNat) (hw_ge : 2 * old_nc.toNat ≤ w.toNat) :
    stBt.wtail[l.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((stBt.wtail[l.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 * E.maxCl ∧
        stBt.wtail[l.toNat]?.getD 0xFFFFFFFF#32 ≠ w) := by
  have hmc := kittenSub_maxCl_bounds hE
  obtain ⟨chains, _, _, _, _, hwc, hbnd⟩ := hinvQ.watches
  have hwt_eq := (hwc l.toNat hl_lt).2
  rw [hwt, hwt_eq]
  cases hlast : (chains[l.toNat]?.getD []).getLast? with
  | none => exact Or.inl rfl
  | some u =>
    have hu_mem := List.mem_of_getLast? hlast
    have hu_lt := (hbnd l.toNat hl_lt u hu_mem).1; rw [hncQ] at hu_lt
    right
    have hu_nat : (BitVec.ofNat 32 u).toNat = u := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hu_nat]
    exact ⟨by omega, fun heq => by have := congrArg BitVec.toNat heq; omega⟩

public theorem k2a_watch_step_preserves_inv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stQ stBt : KittenState} {old_nc l0 l1 : BitVec 32} (hE : E.Valid)
    (hinvQ : KittenInv E.cap P stQ) (hinvBt : KittenInv E.cap P stBt)
    (hmvBt : stBt.max_v = E.mv32) (hsyncBt : KittenTrailSynced stBt)
    (htl_bt : kittenTailEq E.cap ks stBt) (hncQ : stQ.nc = old_nc)
    (hnc_lt : old_nc.toNat < stBt.nc.toNat) (hbt_nv : stBt.nv = stQ.nv)
    (hbt_wh : stBt.whead = stQ.whead) (hbt_wn : stBt.wnext = stQ.wnext)
    (_hbt_wt : stBt.wtail = stQ.wtail)
    (hl0_lt : l0.toNat < 2 * stBt.nv.toNat) (hl1_lt : l1.toNat < 2 * stBt.nv.toNat)
    (hsz2 : 2 ≤ kittenClauseSize stBt old_nc.toNat)
    (hl0_mem : l0.toNat ∈ kittenClauseLits stBt old_nc.toNat)
    (hl1_mem : l1.toNat ∈ kittenClauseLits stBt old_nc.toNat)
    (hlit0 : (stBt.arena[kittenClauseOff stBt old_nc.toNat]?.getD 0#32).toNat = l0.toNat)
    (hlit1 : (stBt.arena[kittenClauseOff stBt old_nc.toNat + 1]?.getD 0#32).toNat = l1.toNat) :
    let stW := kittenWatchStep stBt old_nc l0 l1
    KittenInv E.cap P stW ∧ KittenTrailSynced stW ∧ stW.ShapesOk E ∧
    kittenTailEq E.cap ks stW := by
  intro stW
  have hm := kittenSub_effV_bounds hE; have hmc := kittenSub_maxCl_bounds hE
  have hshBt := kittenInv_shapes_at hE hinvBt hmvBt
  have hclBt := kittenInv_clauses_at hE hinvBt hmvBt
  have hshW := kittenWatchStep_preserves_shapes hshBt old_nc l0 l1
  have hwW : KittenWatchesOk stW := by
    refine kittenWatchStep_preserves_watches hE hshBt hinvBt.watches hnc_lt hclBt.nc_le
      hclBt.nv_le hl0_lt hl1_lt hsz2 hl0_mem hl1_mem hlit0 hlit1 ?_
    intro chains hlen _ hwc
    obtain ⟨chains0, _, h0len, _, _, h0wc, h0bnd⟩ := hinvQ.watches
    have hcheq : chains.flatten = chains0.flatten := by
      congr 1; apply List.ext_getElem (by rw [hlen, h0len, hbt_nv])
      intro x hx1 hx2
      have hx_stBt : x < 2 * stBt.nv.toNat := by omega
      have hx_stQ : x < 2 * stQ.nv.toNat := by omega
      have hc1 := (hwc x hx_stBt).1; have hc2 := (h0wc x hx_stQ).1
      rw [List.getElem?_eq_getElem hx1, Option.getD_some] at hc1
      rw [List.getElem?_eq_getElem hx2, Option.getD_some] at hc2
      rw [hbt_wh, hbt_wn] at hc1
      exact k1_wchain_unique (by rw [← hbt_wn, hshBt.wnext_len]; omega) hc1 hc2
    rw [hcheq]
    constructor <;> intro hmem <;>
      (obtain ⟨ch, hch_m, hw_m⟩ := List.mem_flatten.mp hmem
       obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hch_m
       have hx_q : x < 2 * stQ.nv.toNat := by omega
       have hb := (h0bnd x hx_q _ (by simpa [List.getElem?_eq_getElem hx] using hw_m)).1
       rw [hncQ] at hb; omega)
  have hclW := kittenWatchStep_clausesOk hclBt old_nc l0 l1
  have hbaW := kittenWatchStep_assignOk (kittenBaseAssignOk_cast hinvBt.assign) old_nc l0 l1
  have hreW := kittenWatchStep_reasonOk hinvBt.reasons old_nc l0 l1
  have hsyncW := kittenWatchStep_trailSynced hsyncBt old_nc l0 l1
  have htlW := kittenTailEq_trans htl_bt (kittenTailEq_of_watchStep old_nc l0 l1 hl0_lt hl1_lt)
  exact ⟨kittenInv_of_sub hE hshW hclW hwW hbaW hreW, hsyncW, hshW, htlW⟩

private theorem k2a_assignPost_decisions_eq {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ksPre ksFin : KittenState} {lit rsn : BitVec 32} (hE : E.Valid)
    (hinvPre : KittenInv E.cap P ksPre) (hmvPre : ksPre.max_v = E.mv32)
    (hpost : KittenAssignPost E P ksPre ksFin lit rsn) (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hlit_lt : lit.toNat < 2 * ksPre.nv.toNat)
    (hte_lt : ksPre.trl_end.toNat < ksPre.nv.toNat)
    (hunass : ¬ ∃ i < ksPre.trl_end.toNat,
      (ksPre.trl[i]?.getD 0#32).toNat / 2 = lit.toNat / 2) :
    kittenTrailDecisions ksFin = kittenTrailDecisions ksPre ∧
    ∀ i < ksPre.trl_end.toNat, i < ksFin.trl_end.toNat ∧
      ksFin.trl[i]? = ksPre.trl[i]? ∧
      ksFin.lvlArr[(ksPre.trl[i]?.getD 0#32).toNat / 2]? =
        ksPre.lvlArr[(ksPre.trl[i]?.getD 0#32).toNat / 2]? := by
  have hm := kittenSub_effV_bounds hE
  have hshPre := kittenInv_shapes_at hE hinvPre hmvPre
  have hclPre := kittenInv_clauses_at hE hinvPre hmvPre
  have hmvFin : ksFin.max_v = E.mv32 := hpost.tail.2.1.trans hmvPre
  have hshFin := kittenInv_shapes_at hE hpost.inv hmvFin
  have hte1 : ksFin.trl_end.toNat = ksPre.trl_end.toNat + 1 := by
    rw [hpost.te_eq]; have := hclPre.nv_le; bv_omega
  have hlit_div : (lit >>> 1).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit_lt).1
  have htrl_take_pre : ksFin.trl.take ksPre.trl_end.toNat =
      ksPre.trl.take ksPre.trl_end.toNat := by
    apply List.ext_getElem
    · simp only [List.length_take, hshFin.trl_len, hshPre.trl_len]
    · intro i hi1 _
      have hi_te : i < ksPre.trl_end.toNat := by simp only [List.length_take] at hi1; omega
      simp only [List.getElem_take]
      have := hclPre.nv_le
      have hlen1 : i < ksFin.trl.length := by rw [hshFin.trl_len]; omega
      have hlen2 : i < ksPre.trl.length := by rw [hshPre.trl_len]; omega
      have hg := hpost.trl_old i hi_te
      rwa [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, Option.some.injEq] at hg
  have htrl_take : ksFin.trl.take ksFin.trl_end.toNat =
      ksPre.trl.take ksPre.trl_end.toNat ++ [lit] := by
    rw [hte1, List.take_add_one, htrl_take_pre, hpost.trl_new, Option.toList_some]
  have hrs_lit : ksFin.rsn[lit.toNat / 2]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
    rw [← hlit_div]; exact hpost.rsn_new_ne hrsn_ne
  refine ⟨?_, fun i hi => ⟨by omega, hpost.trl_old i hi, by
    have hlt_x : (ksPre.trl[i]?.getD 0#32).toNat < 2 * ksPre.nv.toNat := by
      refine hinvPre.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi ?_)
      rw [hshPre.trl_len]; have := hclPre.nv_le; omega
    exact hpost.lvl_old _ (by omega) fun h =>
      hunass ⟨i, hi, by rw [← hlit_div]; exact h⟩⟩⟩
  unfold kittenTrailDecisions
  rw [htrl_take, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    k1a_ite_f (fun h => hrs_lit h.2), List.append_nil]
  refine k1a_filterMap_congr fun x hx => ?_
  rw [List.mem_take_iff_getElem] at hx; obtain ⟨i, hi, rfl⟩ := hx
  have hi_te : i < ksPre.trl_end.toNat := by omega
  have hlen2 : i < ksPre.trl.length := by rw [hshPre.trl_len]; have := hclPre.nv_le; omega
  have hlt_x : (ksPre.trl[i]'hlen2).toNat < 2 * ksPre.nv.toNat := by
    refine hinvPre.assign.trl_lt _ ?_
    unfold kittenTrailLits; rw [List.mem_map]
    exact ⟨ksPre.trl[i]'hlen2, List.mem_take_iff_getElem.mpr ⟨i, hi, rfl⟩, rfl⟩
  have hne_v : (ksPre.trl[i]'hlen2).toNat / 2 ≠ (lit >>> 1).toNat := fun h =>
    hunass ⟨i, hi_te, by
      rw [List.getElem?_eq_getElem hlen2, Option.getD_some, ← hlit_div]; exact h⟩
  rw [hpost.lvl_old _ (by omega) hne_v, hpost.rsn_old _ (by omega) hne_v]

public theorem k2a_assignPost_finish {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks stBt ksPre ksFin : KittenState} {uip old_nc jlvl : BitVec 32} (hE : E.Valid)
    (hinvPre : KittenInv E.cap P ksPre) (hmvPre : ksPre.max_v = E.mv32)
    (htl_ks_pre : kittenTailEq E.cap ks ksPre)
    (hpost : KittenAssignPost E P ksPre ksFin uip old_nc) (hnc_ne : old_nc ≠ 0xFFFFFFFF#32)
    (e_nv : ksPre.nv = ks.nv) (e_na : ksPre.nassump = ks.nassump)
    (e_as : ksPre.assump = ks.assump) (e_in : ksPre.incons = ks.incons)
    (e_st : ksPre.status = ks.status) (e_nq : ksPre.neq = ks.neq)
    (e_lvl : ksPre.lvl = jlvl) (e_te : ksPre.trl_end = stBt.trl_end)
    (e_tr : ksPre.trl = stBt.trl) (e_la : ksPre.lvlArr = stBt.lvlArr)
    (e_rs : ksPre.rsn = stBt.rsn) (hj_lt : jlvl.toNat < ks.lvl.toNat)
    (huip_lt_k : uip.toNat < 2 * ks.nv.toNat) (hte_lt_nv : stBt.trl_end.toNat < stBt.nv.toNat)
    (e_bt_nv : stBt.nv = ks.nv)
    (hno_uip : ¬ ∃ i < stBt.trl_end.toNat, (stBt.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2)
    (hdec_ks : ∀ d ∈ kittenTrailDecisions stBt, ∃ i < ks.trl_end.toNat,
      (ks.trl[i]?.getD 0#32).toNat = d ∧ d ∈ kittenTrailDecisions ks ∧
      (ks.lvlArr[d / 2]?.getD 0#32).toNat ≤ jlvl.toNat)
    (hA2_bt : ∀ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ jlvl.toNat →
      i < stBt.trl_end.toNat ∧ stBt.trl[i]? = ks.trl[i]? ∧
      stBt.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]? =
        ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?) :
    KittenAnalyzePost E P ks ksFin true := by
  have hm := kittenSub_effV_bounds hE
  have huip_lt_pre : uip.toNat < 2 * ksPre.nv.toNat := by rw [e_nv]; exact huip_lt_k
  have hte_lt_pre : ksPre.trl_end.toNat < ksPre.nv.toNat := by
    rw [e_te, e_nv, ← e_bt_nv]; exact hte_lt_nv
  have hno_pre : ¬ ∃ i < ksPre.trl_end.toNat,
      (ksPre.trl[i]?.getD 0#32).toNat / 2 = uip.toNat / 2 := by
    rw [e_te, e_tr]; exact hno_uip
  obtain ⟨hdecFin, htrFin⟩ := k2a_assignPost_decisions_eq hE hinvPre hmvPre hpost hnc_ne
    huip_lt_pre hte_lt_pre hno_pre
  have f_lvl : ksFin.lvl = jlvl := hpost.lvl_eq.trans e_lvl
  have f_dec : kittenTrailDecisions ksFin = kittenTrailDecisions stBt := by
    rw [hdecFin]; unfold kittenTrailDecisions; rw [e_te, e_tr, e_la, e_rs]
  have hlwFin : 0 < ksFin.lvl.toNat → ∃ i < ksFin.trl_end.toNat,
      ksFin.lvlArr[(ksFin.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = ksFin.lvl := fun _ => by
    have hte1 : ksFin.trl_end.toNat = ksPre.trl_end.toNat + 1 := by
      rw [hpost.te_eq]; have := (kittenInv_clauses_at hE hinvPre hmvPre).nv_le; bv_omega
    refine ⟨ksPre.trl_end.toNat, by omega, ?_⟩
    rw [hpost.trl_new, Option.getD_some, ← (k1_bv32_div2_lt huip_lt_pre).1,
      hpost.lvl_new, Option.getD_some, hpost.lvl_eq]
  refine ⟨hpost.inv, hpost.sync, hpost.nv_eq.trans e_nv,
    kittenTailEq_trans htl_ks_pre hpost.tail,
    hpost.nassump_eq.trans e_na, hpost.assump_eq.trans e_as,
    hpost.incons_eq.trans e_in, hpost.status_eq.trans e_st, hpost.neq_eq.trans e_nq,
    fun _ => ⟨by rw [f_lvl]; exact hj_lt, hlwFin,
      fun d hd => by rw [f_dec] at hd; rw [f_lvl]; exact hdec_ks d hd,
      fun i hi hlv => by
        rw [f_lvl] at hlv
        obtain ⟨hi_bt, ht_bt, hl_bt⟩ := hA2_bt i hi hlv
        obtain ⟨hi_f, ht_f, hl_f⟩ := htrFin i (by rw [e_te]; exact hi_bt)
        rw [e_tr] at ht_f hl_f; rw [e_la, ht_bt] at hl_f
        exact ⟨hi_f, ht_f.trans ht_bt, hl_f.trans hl_bt⟩⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
