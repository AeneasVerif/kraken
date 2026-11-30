/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Kitten.LemmasBtAdd
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Tactics

/-!
# Leaf `Func.wp` Proofs for `Src.Kitten` (`5/14` fns, `Kissat.Proof.Kitten.WpLeaf`)

Certifies:
- `kitten_max_vars_wp` (`m6MaxVSpec`)
- `kitten_add_ticks_wp` (`k6AddTicksSpec`)
- `kitten_watch_clause_wp` (`k6WatchSpec`)
- `kitten_assign_wp` (`k6AssignSpec`)
- `kitten_move_to_front_wp` (`k6MtfSpec`)

Zero legacy `Full*` imports; zero `@[expose]` on theorems/lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten

open K6MemATactics K6PtrTactics
open scoped K6MemATactics K6PtrTactics

/-- `1/14`: Parametric `Func.wp` proof for `kitten_max_vars`. -/
theorem kitten_max_vars_wp (Γ : Env) :
    ∀ args m Q X, m6MaxVSpec args m Q X → Func.wp Γ kitten_max_vars_body args m Q X := by
  rintro ⟨cap, ⟨⟩⟩ m Q X hQ
  have hbv := k6MaxV_bv64_eq cap.isLt
  have hcap : BitVec.ofNat 64 cap.toNat = cap := BitVec.eq_of_toNat_eq (by simp)
  dsimp only at hbv; rw [hcap] at hbv
  rw [show (0#64 : BitVec 64) = 0 from rfl, show (512#64 : BitVec 64) = 512 from rfl,
    show (1312#64 : BitVec 64) = 1312 from rfl, show (45#64 : BitVec 64) = 45 from rfl,
    show (8192#64 : BitVec 64) = 8192 from rfl, show (24576#64 : BitVec 64) = 24576 from rfl,
    show (524288#64 : BitVec 64) = 524288 from rfl,
    show (0xFFFFFFFFFFFFFFC0#64 : BitVec 64) = 18446744073709551552 from rfl] at hbv
  dsimp only [m6MaxVSpec] at hQ; rw [← hbv] at hQ
  c0_hsteps! <;>
    exact Eq.mp (congrArg (fun v => Q (v, ()) m) (by
      repeat (first | rfl | bv_omega | split))) hQ

/-- `2/14`: Parametric `Func.wp` proof for `kitten_add_ticks`. -/
theorem kitten_add_ticks_wp (Γ : Env) :
    ∀ args m Q X, k6AddTicksSpec args m Q X → Func.wp Γ kitten_add_ticks_body args m Q X := by
  rintro ⟨kPtr, delta, ⟨⟩⟩ m Q X ⟨E, ks, R, hsh, hm, hQ⟩
  have hmA := k6Mem_to_amem hsh hm; clear hm
  c0_hsteps! <;> (obtain ⟨_, hm'⟩ := k6MemA_to_mem hm; exact hQ _ _ hm')

/-- `4/14`: Parametric `Func.wp` proof for `kitten_watch_clause`. -/
theorem kitten_watch_clause_wp (Γ : Env) :
    ∀ args m Q X, k6WatchSpec args m Q X → Func.wp Γ kitten_watch_clause_body args m Q X := by
  rintro ⟨kPtr, cid, l0, l1, ⟨⟩⟩ m Q X ⟨E, ks, R, hsh, hmv, hmc_eq, hcid, hl0, hl1, hm, hQ⟩
  have hmc : E.maxCl ≤ 32768 := E.maxCl_bounds.2
  have h0 := k6_bv32_cid_w0 hcid hmc
  have h1 := k6_bv32_cid_w1 hcid hmc
  have hw0_len : (cid <<< (1 : Nat)).toNat < sz2Cl E := by
    unfold sz2Cl at *; omega
  have hw1_len : ((cid <<< (1 : Nat)) ||| 1#32).toNat < sz2Cl E := by
    unfold sz2Cl at *; omega
  have hcid_len : cid.toNat < szCl E := by unfold szCl; exact hcid
  have hl0_len : l0.toNat < sz2V E := by unfold sz2V; exact hl0
  have hl1_len : l1.toNat < sz2V E := by unfold sz2V; exact hl1
  have hmA := k6Mem_to_amem hsh hm; clear hm
  c0_hsteps_nogrp
  rw [hmv, hmc_eq]
  simp only [k6_ptr_whead, k6_ptr_wlink_from_whead, k6_ptr_clOff_from_wlink, k6_ptr_clSz_from_clOff]
  c0_hsteps!
  · obtain ⟨_, hm'⟩ := k6MemA_to_mem hm
    refine hQ _ (Eq.mp (congrArg (fun x => (K6Mem E kPtr x ⋆ R) _) ?_) hm')
    have hsz2 : (ks.clSz[cid.toNat]?.getD 0#32).toNat = 2 := by bv_omega
    dsimp only [k6WatchStep, k6WatchStep0]; simp only [hsz2, ite_true]; k6_ext
  · obtain ⟨_, hm'⟩ := k6MemA_to_mem hm
    refine hQ _ (Eq.mp (congrArg (fun x => (K6Mem E kPtr x ⋆ R) _) ?_) hm')
    dsimp only [k6WatchStep, k6WatchStep0]
    have hne : (ks.clSz[cid.toNat]?.getD 0#32).toNat ≠ 2 := by bv_omega
    simp only [hne, ite_false]; k6_ext

/-- `5/14`: Parametric `Func.wp` proof for `kitten_assign`. -/
theorem kitten_assign_wp (Γ : Env) :
    ∀ args m Q X, k6AssignSpec args m Q X → Func.wp Γ kitten_assign_body args m Q X := by
  rintro ⟨kPtr, lit, rsn, ⟨⟩⟩ m Q X ⟨E, ks, R, hsh, hmv, hlit, hte, hm, hQ⟩
  obtain ⟨hv_eq, hv_lt⟩ := k6_bv32_div2_lt hlit
  obtain ⟨hn_eq, hn_lt⟩ := k6_bv32_xor1_lt hlit
  have hl_len : lit.toNat < sz2V E := by unfold sz2V; exact hlit
  have hnl_len : (lit ^^^ 1#32).toNat < sz2V E := by unfold sz2V; exact hn_lt
  have hv_len : (lit >>> (1 : Nat)).toNat < szV E := by unfold szV; exact hv_lt
  have hte_len : ks.trl_end.toNat < szV E := by unfold szV; exact hte
  have hmA := k6Mem_to_amem hsh hm; clear hm
  c0_hsteps_nogrp
  rw [hmv]
  c0_hsteps_nogrp
  let ksPre := ((((((ks.putVal lit.toNat 1#8).putVal (lit ^^^ 1#32).toNat 2#8).putArr
    .lvlArr (lit >>> (1 : Nat)).toNat ks.lvl).putArr .rsn (lit >>> (1 : Nat)).toNat rsn).putArr
    .trl ks.trl_end.toNat lit).putHdr .trl_end (ks.trl_end + 1#32))
  let ksU := if (0 : BitVec 32).ult ks.unass then ksPre.putHdr .unass (ks.unass - 1#32) else ksPre
  have hult_iff : (0 : BitVec 32).ult ks.unass = true ↔ 0 < ks.unass.toNat := decide_eq_true_iff
  refine wp_join0 (fun m' => (K6MemA E kPtr ksU ⋆ R) m') ?_ ?_
  · intro J m' hm'
    c0_hsteps!
    · obtain ⟨_, hm''⟩ := k6MemA_to_mem hm
      refine hQ _ (Eq.mp (congrArg (fun x => (K6Mem E kPtr x ⋆ R) _) ?_) hm'')
      have hcond : (lit &&& 1#32) ≠ 0#32 := by
        simpa [K6PtrTactics.k6_bv32_one] using ‹_›
      by_cases hu : (0 : BitVec 32).ult ks.unass = true
      · have hu_nat := hult_iff.mp hu
        dsimp only [ksU, ksPre, k6AssignStep]
        simp only [hu, ite_true, hu_nat, hcond, ne_eq, not_false_eq_true]
        k6_ext <;> simp [hv_eq]
      · have hu_nat : ¬ 0 < ks.unass.toNat := fun hp => hu (hult_iff.mpr hp)
        dsimp only [ksU, ksPre, k6AssignStep]
        simp only [hu, ite_false, hu_nat, hcond, ne_eq, not_false_eq_true, ite_true]
        k6_ext <;> simp [hv_eq]
    · obtain ⟨_, hm''⟩ := k6MemA_to_mem hm
      refine hQ _ (Eq.mp (congrArg (fun x => (K6Mem E kPtr x ⋆ R) _) ?_) hm'')
      have hcond : (lit &&& 1#32) = 0#32 := by
        simpa [K6PtrTactics.k6_bv32_one] using ‹_›
      by_cases hu : (0 : BitVec 32).ult ks.unass = true
      · have hu_nat := hult_iff.mp hu
        dsimp only [ksU, ksPre, k6AssignStep]
        simp only [hu, ite_true, hu_nat, hcond, ne_eq, not_true_eq_false, ite_false]
        k6_ext <;> simp [hv_eq]
      · have hu_nat : ¬ 0 < ks.unass.toNat := fun hp => hu (hult_iff.mpr hp)
        dsimp only [ksU, ksPre, k6AssignStep]
        simp only [hu, ite_false, hu_nat, hcond, ne_eq, not_true_eq_false]
        k6_ext <;> simp [hv_eq]
  · intro J hJ
    c0_hsteps!
    · have hu : (0 : BitVec 32).ult ks.unass = true := by
        apply hult_iff.mpr; revert hc; k6_field; intro hc; bv_omega
      refine hJ _ (Eq.mp (congrArg (fun x => (K6MemA E kPtr x ⋆ R) _) ?_) hm)
      dsimp only [ksU, ksPre]; simp only [hu, ite_true]
      k6_ext <;> (first | rfl | (simp only [hv_eq, K6PtrTactics.k6_bv32_one]; rfl))
    · have hu : (0 : BitVec 32).ult ks.unass = false :=
        Bool.eq_false_iff.mpr fun h => by
          have := hult_iff.mp h; revert hc; k6_field; intro hc; bv_omega
      refine hJ _ (Eq.mp (congrArg (fun x => (K6MemA E kPtr x ⋆ R) _) ?_) hm)
      dsimp only [ksU, ksPre]; simp only [hu, Bool.false_eq_true, ite_false]
      k6_ext <;> (first | rfl | (simp only [hv_eq, K6PtrTactics.k6_bv32_one]; rfl))

private def K6MtfSt (E : K6Sub) (ks ks' : K6State) : Prop :=
  ks'.ShapesOk E ∧ ∃ qf ql qs qst qp qn qsa,
    ks' = { ks with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                    qprev := qp, qnext := qn, qstampArr := qsa }

private theorem K6MtfSt.base {E : K6Sub} {ks : K6State} (hsh : ks.ShapesOk E) :
    K6MtfSt E ks ks :=
  ⟨hsh, ks.qfirst, ks.qlast, ks.qsearch, ks.qstamp, ks.qprev, ks.qnext, ks.qstampArr,
    by cases ks; rfl⟩

private theorem K6MtfSt.nv_eq {E : K6Sub} {ks ks' : K6State} (r : K6MtfSt E ks ks') :
    ks'.nv = ks.nv := by rcases r.2 with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

private theorem K6MtfSt.mv_eq {E : K6Sub} {ks ks' : K6State} (r : K6MtfSt E ks ks') :
    ks'.max_v = ks.max_v := by rcases r.2 with ⟨_, _, _, _, _, _, _, rfl⟩; rfl

private theorem K6MtfSt.putHdr {E : K6Sub} {ks ks' : K6State} (r : K6MtfSt E ks ks')
    (f : K6HdrField) (hf : f = .qfirst ∨ f = .qlast ∨ f = .qsearch ∨ f = .qstamp)
    (v : BitVec 32) : K6MtfSt E ks (ks'.putHdr f v) := by
  rcases r with ⟨hsh, qf, ql, qs, qst, qp, qn, qsa, rfl⟩
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨hsh.putHdr _ v, _, _, _, _, qp, qn, qsa, rfl⟩

private theorem K6MtfSt.putArr {E : K6Sub} {ks ks' : K6State} (r : K6MtfSt E ks ks')
    (f : K6ArrField) (hf : f = .qprev ∨ f = .qnext ∨ f = .qstampArr) (i : Nat)
    (v : BitVec 32) : K6MtfSt E ks (ks'.putArr f i v) := by
  rcases r with ⟨hsh, qf, ql, qs, qst, qp, qn, qsa, rfl⟩
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨hsh.putArr _ i v, qf, ql, qs, qst, _, _, _, rfl⟩

private theorem K6MtfSt.finishA {E : K6Sub} {ks ks' : K6State} {kPtr : BitVec 64}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post []}
    (hQ : ∀ qf' ql' qs' qst' qp' qn' qsa' m',
      let ks' : K6State := { ks with qfirst := qf', qlast := ql', qsearch := qs', qstamp := qst',
                                     qprev := qp', qnext := qn', qstampArr := qsa' }
      ks'.ShapesOk E → (K6Mem E kPtr ks' ⋆ R) m' → Q () m')
    (r : K6MtfSt E ks ks') (hm' : (K6MemA E kPtr ks' ⋆ R) m') : Q () m' := by
  obtain ⟨hsh, hm''⟩ := k6MemA_to_mem hm'
  rcases r with ⟨_, qf, ql, qs, qst, qp, qn, qsa, rfl⟩
  exact hQ qf ql qs qst qp qn qsa m' hsh hm''

/-- `7/14`: Parametric `Func.wp` proof for `kitten_move_to_front`. -/
theorem kitten_move_to_front_wp (Γ : Env) :
    ∀ args m Q X, k6MtfSpec args m Q X → Func.wp Γ kitten_move_to_front_body args m Q X := by
  rintro ⟨kPtr, v, ⟨⟩⟩ m Q X ⟨E, ks, R, hsh, hmv, hnv, hm, hQ⟩
  have hmA := k6Mem_to_amem hsh hm; clear hm
  c0_hsteps_nogrp
  · exact hQ _ _ _ _ _ _ _ m hsh (k6MemA_to_mem hmA).2
  · exact hQ _ _ _ _ _ _ _ m hsh (k6MemA_to_mem hmA).2
  · have hv_lt : v.toNat < ks.nv.toNat := by bv_omega
    have hv_len : v.toNat < szV E := by unfold szV; omega
    have hv2_len : (v <<< (1 : Nat)).toNat < sz2V E := by
      have := K6PtrTactics.k6_shl1_toNat v; unfold sz2V; omega
    rw [hmv]
    c0_hsteps_nogrp
    let pv := ks.qprev[v.toNat]?.getD 0#32
    let nxt := ks.qnext[v.toNat]?.getD 0#32
    refine wp_join_state0 (α := K6State)
      (fun st m' => K6MtfSt E ks st ∧ (K6MemA E kPtr st ⋆ R) m') ?_ ?_
    · intro J1 ks1 m1 ⟨hr1, hm1⟩
      have hnv1 := hr1.nv_eq; have hmv1 := hr1.mv_eq
      c0_hsteps_nogrp
      refine wp_join_state0 (α := K6State)
        (fun st m' => K6MtfSt E ks st ∧ (K6MemA E kPtr st ⋆ R) m') ?_ ?_
      · intro J2 ks2 m2 ⟨hr2, hm2⟩
        have hnv2 := hr2.nv_eq; have hmv2 := hr2.mv_eq
        c0_hsteps_nogrp
        refine wp_join_state0 (α := K6State)
          (fun st m' => K6MtfSt E ks st ∧ (K6MemA E kPtr st ⋆ R) m') ?_ ?_
        · intro J3 ks3 m3 ⟨hr3, hm3⟩
          have hnv3 := hr3.nv_eq; have hmv3 := hr3.mv_eq
          c0_hsteps_nogrp
          let ol := ks3.qlast
          refine wp_join_state0 (α := K6State)
            (fun st m' => K6MtfSt E ks st ∧ (K6MemA E kPtr st ⋆ R) m') ?_ ?_
          · intro J4 ks4 m4 ⟨hr4, hm4⟩
            c0_hsteps_nogrp
            refine wp_join_state0 (α := K6State)
              (fun st m' => K6MtfSt E ks st ∧ (K6MemA E kPtr st ⋆ R) m') ?_ ?_
            · intro J5 ks5 m5 ⟨hr5, hm5⟩
              c0_hsteps!
              · exact (hr5.putHdr .qsearch (Or.inr (Or.inr (Or.inl rfl))) v).finishA hQ hm
              · exact hr5.finishA hQ hm5
            · intro J5 hJ5
              c0_hsteps!
              · exact hJ5 _ _ ⟨(hr4.putHdr .qstamp (Or.inr (Or.inr (Or.inr rfl))) _).putArr
                  .qstampArr (Or.inr (Or.inr rfl)) _ _, hm⟩
              · exact hJ5 _ _ ⟨hr4, hm4⟩
          · intro J4 hJ4
            c0_hsteps_nogrp
            · c0_hsteps!
              exact hJ4 _ _ ⟨(((hr3.putArr .qprev (Or.inl rfl) v.toNat ol).putArr .qnext
                (Or.inr (Or.inl rfl)) v.toNat 0xFFFFFFFF#32).putHdr .qlast
                (Or.inr (Or.inl rfl)) v).putHdr .qfirst (Or.inl rfl) v, hm⟩
            · have hol_len : ol.toNat < szV E := by
                have : ol.toNat < ks.nv.toNat := by dsimp only [ol]; rw [← hnv3]; bv_omega
                unfold szV; omega
              c0_hsteps!
              exact hJ4 _ _ ⟨(((hr3.putArr .qprev (Or.inl rfl) v.toNat ol).putArr .qnext
                (Or.inr (Or.inl rfl)) v.toNat 0xFFFFFFFF#32).putHdr .qlast
                (Or.inr (Or.inl rfl)) v).putArr .qnext (Or.inr (Or.inl rfl)) ol.toNat v, hm⟩
        · intro J3 hJ3
          c0_hsteps_nogrp
          · c0_hsteps!; exact hJ3 _ _ ⟨hr2.putHdr .qlast (Or.inr (Or.inl rfl)) pv, hm⟩
          · have hn_len : nxt.toNat < szV E := by
              have : nxt.toNat < ks.nv.toNat := by dsimp only [nxt]; rw [← hnv2]; bv_omega
              unfold szV; omega
            c0_hsteps!
            exact hJ3 _ _ ⟨hr2.putArr .qprev (Or.inl rfl) nxt.toNat pv, hm⟩
      · intro J2 hJ2
        c0_hsteps_nogrp
        · c0_hsteps!; exact hJ2 _ _ ⟨hr1.putHdr .qfirst (Or.inl rfl) nxt, hm⟩
        · have hp_len : pv.toNat < szV E := by
            have : pv.toNat < ks.nv.toNat := by dsimp only [pv]; rw [← hnv1]; bv_omega
            unfold szV; omega
          c0_hsteps!
          exact hJ2 _ _ ⟨hr1.putArr .qnext (Or.inr (Or.inl rfl)) pv.toNat nxt, hm⟩
    · intro J1 hJ1
      c0_hsteps!
      · exact hJ1 _ _ ⟨(K6MtfSt.base hsh).putHdr .qsearch (Or.inr (Or.inr (Or.inl rfl))) pv, hm⟩
      · exact hJ1 _ _ ⟨(K6MtfSt.base hsh).putHdr .qsearch (Or.inr (Or.inr (Or.inl rfl))) nxt, hm⟩
      · exact hJ1 _ _ ⟨K6MtfSt.base hsh, hmA⟩
      · exact hJ1 _ _ ⟨K6MtfSt.base hsh, hmA⟩
      · exact hJ1 _ _ ⟨K6MtfSt.base hsh, hmA⟩

end LeanQbe.T.Examples.Kissat.Proof.Kitten

end
