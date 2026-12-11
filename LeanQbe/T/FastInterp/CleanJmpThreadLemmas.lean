/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CleanJmpLemmas

/-!
# Jump-Threading Pass Soundness (`LeanQbe.T.FastInterp.CleanJmpThreadLemmas`)

`0`-sorry `<= std3` simulation proofs for the local jump-threading pass `threadLocalJmps 0`
in `Fuse.cleanProgJmps` (`optThread0_slice0Wf`, `packSlicesZero_code_get`, and
`packSlicesZero_thread_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 4. Jump-Threading Pass Soundness (`packSlicesZero_thread_sound`) -/

@[expose] public def reloc0 (ins : Instr) (entry : Nat) : Instr :=
  match instrTgt? ins with
  | some tgt => jmpSetTgt ins (UInt32.ofNat (entry + tgt.toNat))
  | none => ins

private theorem jmpSetTgt_self_nat {ins : Instr} {tgt : UInt32}
    (ht : instrTgt? ins = some tgt) : jmpSetTgt ins (UInt32.ofNat tgt.toNat) = ins := by
  rw [UInt32.ofNat_toNat]
  cases ins <;> dsimp only [instrTgt?] at ht <;> cases ht <;> rfl

private theorem jmpSetTgt_ne_ctrl {ins : Instr} {tgt t1 : UInt32}
    (ht : instrTgt? ins = some tgt) :
    (∀ fn a r, jmpSetTgt ins t1 ≠ .call fn a r) ∧
    (∀ t i a r ar rc, jmpSetTgt ins t1 ≠ .callTable t i a r ar rc) ∧
    (∀ r, jmpSetTgt ins t1 ≠ .ret r) := by
  cases ins <;> dsimp only [instrTgt?] at ht <;> cases ht <;>
    (dsimp only [jmpSetTgt]
     exact ⟨fun _ _ _ h => Instr.noConfusion h,
       fun _ _ _ _ _ _ h => Instr.noConfusion h,
       fun _ h => Instr.noConfusion h⟩)

public theorem packSlicesZero_code_get {P : Prog} (slices : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    {idx k : Nat} (hidx : idx < P.fns.size) (hk : k < (slices.getD idx #[]).size) :
    (packSlicesZero P.fnNames P.fns slices P.callTables).code[
        ((packSlicesZero P.fnNames P.fns slices P.callTables).fns.getD idx default).entry.toNat +
          k]? =
      some (reloc0 (slices.getD idx #[])[k]
        ((packSlicesZero P.fnNames P.fns slices P.callTables).fns.getD idx default).entry.toNat)
      := by
  obtain ⟨_, hfns_q, _, hper⟩ :=
    packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables
  have hidx_q : idx < (packSlicesZero P.fnNames P.fns slices P.callTables).fns.size :=
    hfns_q ▸ hidx
  rw [array_getD_lt _ default hidx_q]
  obtain ⟨he, _, _, _, _, hcode⟩ := hper idx hidx
  have hremap := remapFnSlice_getElem? (slices.getD idx #[]) 0 (prefixSliceSum slices idx) k hk
  rw [he, hcode k hk, hremap]
  dsimp only [reloc0]
  cases ht : instrTgt? (slices.getD idx #[])[k] with
  | none =>
    have hjn : jmpTgtLocal? 0 (slices.getD idx #[]).size (slices.getD idx #[])[k] = none := by
      unfold jmpTgtLocal?; rw [ht]
    split
    · rfl
    · rw [hjn]
  | some tgt =>
    obtain ⟨_, _, hwfr⟩ := hsw idx hidx
    have hk_add : k < 0 + (slices.getD idx #[]).size := by rw [Nat.zero_add]; exact hk
    obtain ⟨ins, hg_sl, hins_wf⟩ :=
      wfRange_getElem 0 (slices.getD idx #[]).size k hwfr (Nat.zero_le _) hk_add
    have hins_eq : ins = (slices.getD idx #[])[k] := by
      simp only [Array.getElem?_eq_getElem hk] at hg_sl
      exact (Option.some.inj hg_sl).symm
    rw [hins_eq] at hins_wf
    have ⟨_, hlt_t⟩ := jmpTgtLocal?_wf hins_wf ht
    simp only [UInt32.toNat_zero, UInt32.toNat_ofNat'] at hlt_t
    have hmod_le := Nat.mod_le (slices.getD idx #[]).size (2 ^ 32)
    have hjt : jmpTgtLocal? 0 (slices.getD idx #[]).size (slices.getD idx #[])[k] =
        some tgt.toNat := by
      have h := jmpTgtLocal?_of_instrTgt? (len := (slices.getD idx #[]).size) ht (Nat.zero_le _)
        (by rw [Nat.sub_zero]; omega)
      rwa [Nat.sub_zero] at h
    by_cases he0 : 0 = prefixSliceSum slices idx
    · simp only [he0, ↓reduceIte]
      rw [← he0, Nat.zero_add]
      exact congrArg some (jmpSetTgt_self_nat ht).symm
    · simp only [he0, ↓reduceIte, hjt]

public theorem packSlicesFor_code_get {P : Prog} (slices : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    {idx k : Nat} (hidx : idx < P.fns.size) (hk : k < (slices.getD idx #[]).size) :
    (packSlicesFor P slices).code[
        ((packSlicesFor P slices).fns.getD idx default).entry.toNat + k]? =
      some (reloc0 (slices.getD idx #[])[k]
        ((packSlicesFor P slices).fns.getD idx default).entry.toNat) :=
  packSlicesZero_code_get slices htot_lt hsw hidx hk

@[expose] public def optThread0 (sl : Array Instr) : Array Instr :=
  if sl.size ≤ 1 then sl else threadLocalJmps 0 sl

private theorem optThread0_size (sl : Array Instr) : (optThread0 sl).size = sl.size := by
  unfold optThread0
  split
  · rfl
  · simp [threadLocalJmps]

private theorem chaseLocal_go_lt (sl : Array Instr) (start : Nat) :
    ∀ fuel cur, cur < sl.size → chaseLocal.go 0 sl start fuel cur < sl.size := by
  intro fuel
  induction fuel with
  | zero => intro cur hcur; exact hcur
  | succ fuel' ih =>
    intro cur hcur
    unfold chaseLocal.go
    cases hg : sl[cur]? with
    | none => exact hcur
    | some ins =>
      cases ins with
      | jmp tgt =>
        dsimp only
        by_cases hcond : (tgt.toNat - 0 < sl.size && (tgt.toNat - 0 != cur) &&
            (tgt.toNat - 0 != start)) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact ih (tgt.toNat - 0) hcond.1.1
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hcur
      | _ => exact hcur

private theorem chaseLocal_lt (sl : Array Instr) (start : Nat) (h : start < sl.size) :
    chaseLocal 0 sl start < sl.size :=
  chaseLocal_go_lt sl start (min sl.size 64) start h

private theorem threadLocalJmps_get (entry : Nat) (sl : Array Instr) {j : Nat}
    (hj : j < sl.size) :
    (threadLocalJmps entry sl)[j]'(by simp [threadLocalJmps, hj]) =
      match jmpTgtLocal? entry sl.size sl[j] with
      | some tOff => jmpSetTgt sl[j] (UInt32.ofNat (entry + chaseLocal entry sl tOff))
      | none => sl[j] := by
  unfold threadLocalJmps
  rw [Array.getElem_map]
  rfl

public theorem optThread0_slice0Wf {fns : Array FnInfo} {fn : FnInfo} {sl : Array Instr}
    (hwf : Slice0Wf fns fn sl) (hsl_lt : sl.size < 2 ^ 32) :
    Slice0Wf fns fn (optThread0 sl) := by
  unfold optThread0
  split
  · exact hwf
  · next hgt =>
    obtain ⟨hpos, hlast, hwfr⟩ := hwf
    have hsz : (threadLocalJmps 0 sl).size = sl.size := by simp [threadLocalJmps]
    refine ⟨by omega, ?_, ?_⟩
    · have hsub : sl.size - 1 < sl.size := Nat.sub_lt hpos Nat.one_pos
      have hsub' : (threadLocalJmps 0 sl).size - 1 < (threadLocalJmps 0 sl).size := by omega
      rw [array_getD_lt _ .trap hsub']
      rw [array_getD_lt _ .trap hsub] at hlast
      simp only [hsz, threadLocalJmps_get 0 sl hsub]
      split
      · rw [jmpSetTgt_isTerm]; exact hlast
      · exact hlast
    · have haux : ∀ c, c ≤ sl.size →
          wfRange (threadLocalJmps 0 sl) fns
            { fn with entry := 0, codeLen := UInt32.ofNat (threadLocalJmps 0 sl).size }
            (sl.size - c) c = true := by
        intro c
        induction c with
        | zero => intro _; simp [wfRange]
        | succ c' ih =>
          intro hc_le
          have j_lt : sl.size - (c' + 1) < sl.size := by omega
          have j_lt' : sl.size - (c' + 1) < (threadLocalJmps 0 sl).size := by omega
          unfold wfRange
          rw [Array.getElem?_eq_getElem j_lt']
          have hget := threadLocalJmps_get 0 sl j_lt
          have hj_add : sl.size - (c' + 1) < 0 + sl.size := by rw [Nat.zero_add]; exact j_lt
          obtain ⟨ins, hg_sl, hins_wf⟩ :=
            wfRange_getElem 0 sl.size (sl.size - (c' + 1)) hwfr (Nat.zero_le _) hj_add
          have hins_eq : sl[sl.size - (c' + 1)] = ins := by
            simp only [Array.getElem?_eq_getElem j_lt] at hg_sl
            exact Option.some.inj hg_sl
          have hstep : Instr.wf fns
              { fn with entry := 0, codeLen := UInt32.ofNat (threadLocalJmps 0 sl).size }
              (threadLocalJmps 0 sl)[sl.size - (c' + 1)] = true := by
            rw [hget, hins_eq]
            cases hjt : jmpTgtLocal? 0 sl.size ins with
            | none =>
              have hno : instrTgt? ins = none := by
                rcases jmpTgtLocal?_none hjt with hnone | ⟨tgt, ht, hnot⟩
                · exact hnone
                · have ⟨_, hlt⟩ := jmpTgtLocal?_wf hins_wf ht
                  simp only [UInt32.toNat_zero, UInt32.toNat_ofNat',
                    Nat.mod_eq_of_lt hsl_lt] at hlt
                  exact False.elim (hnot ⟨Nat.zero_le _, by omega⟩)
              exact instr_wf_reloc_noTgt hins_wf hno rfl rfl
            | some tOff =>
              obtain ⟨tgt, ht, _, hlt_off, rfl⟩ := jmpTgtLocal?_eq_some hjt
              have hchase_lt := chaseLocal_lt sl (tgt.toNat - 0) hlt_off
              have hch_lt32 : chaseLocal 0 sl (tgt.toNat - 0) < 2 ^ 32 := by omega
              have hch_nat : (UInt32.ofNat (0 + chaseLocal 0 sl (tgt.toNat - 0))).toNat =
                  chaseLocal 0 sl (tgt.toNat - 0) := by
                rw [Nat.zero_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hch_lt32]
              have hsz_lt32 : (threadLocalJmps 0 sl).size < 2 ^ 32 := by omega
              exact jmpSetTgt_wf hins_wf ht rfl (by
                simp only [UInt32.toNat_zero, UInt32.toNat_ofNat',
                  Nat.mod_eq_of_lt hsz_lt32, hch_nat]
                omega)
          simp only [hstep, Bool.true_and]
          have hnext : sl.size - (c' + 1) + 1 = sl.size - c' := by omega
          rw [hnext]
          exact ih (by omega)
      have hf := haux sl.size (Nat.le_refl _)
      simpa [hsz, Nat.sub_self] using hf

private theorem state_with_pc_eq (s : AVM.State) {pc' : Nat} (h : s.pc = pc') :
    { s with pc := pc' } = s := by
  cases s; cases h; rfl

private theorem chaseLocal_go_run {P : Prog} (slices : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    {idx : Nat} (hidx : idx < P.fns.size) (start : Nat) :
    ∀ fuel cur (_hcur : cur < (slices.getD idx #[]).size) n (s : AVM.State) {rs m'},
      let Q := packSlicesFor P slices
      s.pc = (Q.fns.getD idx default).entry.toNat + cur →
      AVM.run Q n s = .done rs m' →
      let tgtPc := (Q.fns.getD idx default).entry.toNat +
        chaseLocal.go 0 (slices.getD idx #[]) start fuel cur
      ∃ n' ≤ n, AVM.run Q n' { s with pc := tgtPc } = .done rs m' := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur _ n s rs m' Q hpc hrun tgtPc
    have hpc' : s.pc = tgtPc := by dsimp only [tgtPc]; unfold chaseLocal.go; exact hpc
    exact ⟨n, Nat.le_refl n, by rw [state_with_pc_eq s hpc']; exact hrun⟩
  | succ fuel' ih =>
    intro cur hcur n s rs m' Q hpc hrun tgtPc
    let sl := slices.getD idx #[]
    change cur < sl.size at hcur
    cases hg : sl[cur]? with
    | none =>
      have hpc' : s.pc = tgtPc := by
        dsimp only [tgtPc]; change _ = (Q.fns.getD idx default).entry.toNat +
          chaseLocal.go 0 sl start (fuel' + 1) cur
        unfold chaseLocal.go; rw [hg]; exact hpc
      exact ⟨n, Nat.le_refl n, by rw [state_with_pc_eq s hpc']; exact hrun⟩
    | some ins =>
      cases ins with
      | jmp tgt =>
        by_cases hcond : (tgt.toNat - 0 < sl.size && (tgt.toNat - 0 != cur) &&
            (tgt.toNat - 0 != start)) = true
        · have hcond' := hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
          have hnxt_lt : tgt.toNat < sl.size := by omega
          have hget_sl : sl[cur] = .jmp tgt := by
            rw [Array.getElem?_eq_getElem hcur] at hg
            exact Option.some.inj hg
          have hfns_q := (packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables).2.1
          have hidx_q : idx < Q.fns.size := hfns_q ▸ hidx
          have hcode := packSlicesZero_code_get slices htot_lt hsw hidx hcur
          change Q.code[(Q.fns.getD idx default).entry.toNat + cur]? =
            some (reloc0 sl[cur] (Q.fns.getD idx default).entry.toNat) at hcode
          rw [hget_sl] at hcode
          dsimp only [reloc0, instrTgt?, jmpSetTgt] at hcode
          have hstep : AVM.step Q s = .next
              { s with pc := (Q.fns.getD idx default).entry.toNat + tgt.toNat } := by
            have hgetQ : Q.code[s.pc]? =
                some (.jmp (UInt32.ofNat ((Q.fns.getD idx default).entry.toNat + tgt.toNat))) := by
              rw [hpc]; exact hcode
            have hle_sum : prefixSliceSum slices (idx + 1) ≤ prefixSliceSum slices P.fns.size :=
              prefixSliceSum_mono slices (idx + 1) P.fns.size (by omega)
            simp only [prefixSliceSum] at hle_sum
            have he :=
              ((packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables).2.2.2 idx hidx).1
            have he' : (Q.fns.getD idx default).entry.toNat = prefixSliceSum slices idx := by
              rw [array_getD_lt _ default hidx_q]; exact he
            dsimp only [sl] at hnxt_lt
            have hlt32 : (Q.fns.getD idx default).entry.toNat + tgt.toNat < 2 ^ 32 := by
              rw [he']; omega
            rw [AVM.step, hgetQ]
            dsimp only [AVM.dstep, Instr.sem]
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
          obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hstep n rs m' hrun
          obtain ⟨n', hn', hrun'⟩ :=
            ih (tgt.toNat - 0) hcond'.1.1 n1
              { s with pc := (Q.fns.getD idx default).entry.toNat + tgt.toNat }
              (by dsimp only; rw [Nat.sub_zero]) hrun1
          have htgt_eq : tgtPc = (Q.fns.getD idx default).entry.toNat +
              chaseLocal.go 0 (slices.getD idx #[]) start fuel' (tgt.toNat - 0) := by
            dsimp only [tgtPc]
            conv => lhs; unfold chaseLocal.go
            rw [show (slices.getD idx #[])[cur]? = some (.jmp tgt) from hg]
            dsimp only
            dsimp only [sl] at hcond
            simp only [Nat.zero_le, ↓reduceIte, hcond]
          refine ⟨n', by omega, ?_⟩
          rw [htgt_eq]
          simpa [Nat.sub_zero] using hrun'
        · have hpc' : s.pc = tgtPc := by
            dsimp only [tgtPc]; change _ = (Q.fns.getD idx default).entry.toNat +
              chaseLocal.go 0 sl start (fuel' + 1) cur
            unfold chaseLocal.go; rw [hg]; dsimp only
            have hcf : (tgt.toNat - 0 < sl.size && (tgt.toNat - 0 != cur) &&
                (tgt.toNat - 0 != start)) = false := Bool.eq_false_iff.mpr hcond
            simp only [Nat.zero_le, ↓reduceIte, hcf, Bool.false_eq_true]
            exact hpc
          exact ⟨n, Nat.le_refl n, by rw [state_with_pc_eq s hpc']; exact hrun⟩
      | _ =>
        have hpc' : s.pc = tgtPc := by
          dsimp only [tgtPc]; change _ = (Q.fns.getD idx default).entry.toNat +
            chaseLocal.go 0 sl start (fuel' + 1) cur
          unfold chaseLocal.go; rw [hg]; exact hpc
        exact ⟨n, Nat.le_refl n, by rw [state_with_pc_eq s hpc']; exact hrun⟩

public theorem map_optThread0_prefix (slices : Array (Array Instr)) :
    ∀ k, k ≤ slices.size → prefixSliceSum (slices.map optThread0) k = prefixSliceSum slices k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k' ih =>
    have hlt : k' < slices.size := by omega
    simp only [prefixSliceSum, ih (by omega)]
    rw [array_getD_lt (slices.map optThread0) #[] (by simp [hlt]),
      array_getD_lt slices #[] hlt, Array.getElem_map, optThread0_size]

private theorem fnInfo_eq {a b : FnInfo} (h1 : a.entry = b.entry) (h2 : a.codeLen = b.codeLen)
    (h3 : a.arity = b.arity) (h4 : a.retCount = b.retCount) (h5 : a.numSlots = b.numSlots) :
    a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; rfl

private theorem map_optThread0_fns_eq {P : Prog} (slices : Array (Array Instr))
    (hsz : slices.size = P.fns.size)
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32) :
    (packSlicesZero P.fnNames P.fns (slices.map optThread0) P.callTables).fns =
      (packSlicesZero P.fnNames P.fns slices P.callTables).fns := by
  let slices' := slices.map optThread0
  have htot_lt' : prefixSliceSum slices' P.fns.size < 2 ^ 32 := by
    rw [map_optThread0_prefix slices P.fns.size (by omega)]; exact htot_lt
  obtain ⟨_, hfns_q, _, hper_q⟩ := packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables
  obtain ⟨_, hfns_q', _, hper_q'⟩ :=
    packSlicesZero_props P.fnNames P.fns slices' htot_lt' P.callTables
  apply Array.ext
  · rw [hfns_q', hfns_q]
  · intro i hi1 hi2
    have hi : i < P.fns.size := by rw [← hfns_q']; exact hi1
    obtain ⟨he1, hcl1, ha1, hrc1, hns1, _⟩ := hper_q i hi
    obtain ⟨he2, hcl2, ha2, hrc2, hns2, _⟩ := hper_q' i hi
    have hsz_i : (slices'.getD i #[]).size = (slices.getD i #[]).size := by
      rw [array_getD_lt _ #[] (by simp [slices', hsz, hi]), Array.getElem_map, optThread0_size,
        ← array_getD_lt slices #[] (by omega)]
    refine fnInfo_eq ?_ ?_ (ha2.trans ha1.symm) (hrc2.trans hrc1.symm) (hns2.trans hns1.symm)
    · apply UInt32.toNat.inj; rw [he2, he1, map_optThread0_prefix slices i (by omega)]
    · apply UInt32.toNat.inj; rw [hcl2, hcl1, hsz_i]

private inductive ValidFrame0 (Q : Prog) : AVM.SavedFrame → Prop where
  | mk {sf : AVM.SavedFrame} (idx k : Nat) (hidx : idx < Q.fns.size)
      (hk : k < Q.fns[idx].codeLen.toNat)
      (hpc : sf.pc = Q.fns[idx].entry.toNat + k)
      (hfr : sf.frame.length = Q.fns[idx].numSlots.toNat)
      (hrc : sf.retCount = Q.fns[idx].retCount.toNat) :
      ValidFrame0 Q sf

private inductive ValidState0 (Q : Prog) : AVM.State → Prop where
  | mk {s : AVM.State} (idx k : Nat) (hidx : idx < Q.fns.size)
      (hk : k < Q.fns[idx].codeLen.toNat)
      (hpc : s.pc = Q.fns[idx].entry.toNat + k)
      (hfr : s.frame.length = Q.fns[idx].numSlots.toNat)
      (hrc : s.retCount = Q.fns[idx].retCount.toNat)
      (hstk : ∀ sf ∈ s.stk, ValidFrame0 Q sf) :
      ValidState0 Q s

private theorem packSlicesZero_thread_aux {P : Prog} (hwf : P.wf = true)
    (slices : Array (Array Instr)) (hsz : slices.size = P.fns.size)
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    {rs : List UInt64} {m' : Mem 64}
    (n : Nat) (s : AVM.State)
    (hvs : ValidState0 (packSlicesFor P slices) s)
    (hrun : AVM.run (packSlicesFor P slices) n s = .done rs m') :
    ∃ n', AVM.run (packSlicesFor P (slices.map optThread0)) n' s =
      .done rs m' := by
  let slices' := slices.map optThread0
  let Q := packSlicesFor P slices
  let Q' := packSlicesFor P slices'
  change ValidState0 Q s at hvs
  change AVM.run Q n s = .done rs m' at hrun
  have htot_lt' : prefixSliceSum slices' P.fns.size < 2 ^ 32 := by
    rw [map_optThread0_prefix slices P.fns.size (by omega)]; exact htot_lt
  have hsw' : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices'.getD i #[]) := by
    intro i hi
    have hle_sum : prefixSliceSum slices (i + 1) ≤ prefixSliceSum slices P.fns.size :=
      prefixSliceSum_mono slices (i + 1) P.fns.size (by omega)
    simp only [prefixSliceSum] at hle_sum
    rw [array_getD_lt _ #[] (by simp [slices', hsz, hi]), Array.getElem_map,
      ← array_getD_lt slices #[] (by omega)]
    exact optThread0_slice0Wf (hsw i hi) (by omega)
  have hqwc : Q.wf = true ∧ Q.closed = true :=
    packSlicesZero_wf_closed hwf slices htot_lt hsw
  obtain ⟨_, hfns_q, _, hper_q⟩ := packSlicesFor_props P slices htot_lt
  obtain ⟨_, hfns_q', _, _⟩ := packSlicesFor_props P slices' htot_lt'
  have hfns_eq : Q'.fns = Q.fns := map_optThread0_fns_eq slices hsz htot_lt
  have hct_q : Q.callTables = P.callTables :=
    packSlicesZero_callTables P.fnNames P.fns slices P.callTables
  have hct_q' : Q'.callTables = P.callTables :=
    packSlicesZero_callTables P.fnNames P.fns slices' P.callTables
  rcases hvs with ⟨idx, k, hidx_q, hk_q, hspc, hflen, hrc, hstk⟩
  dsimp only [Q] at hidx_q hk_q hspc hflen hrc hstk
  have hidx : idx < P.fns.size := hfns_q ▸ hidx_q
  have hidx_q' : idx < Q'.fns.size := hfns_q' ▸ hidx
  obtain ⟨_, hcl_q, _, _, _, _⟩ := hper_q idx hidx
  have hk_sl : k < (slices.getD idx #[]).size := by
    rw [← hcl_q]; exact hk_q
  have hsz'_idx : (slices'.getD idx #[]).size = (slices.getD idx #[]).size := by
    rw [array_getD_lt _ #[] (by simp [slices', hsz, hidx]), Array.getElem_map,
      optThread0_size, array_getD_lt slices #[] (by omega)]
  have hgetQ := packSlicesFor_code_get slices htot_lt hsw hidx hk_sl
  have hk_sl' : k < (slices'.getD idx #[]).size := by rw [hsz'_idx]; exact hk_sl
  have hgetQ' := packSlicesFor_code_get slices' htot_lt' hsw' hidx hk_sl'
  rw [array_getD_lt _ default hidx_q] at hgetQ
  rw [array_getD_lt _ default hidx_q'] at hgetQ'
  have hmem_fn : Q.fns[idx] ∈ Q.fns.toList := List.getElem_mem (by simpa using hidx_q)
  obtain ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hqwc.1 hmem_fn
  have hfn_cl := prog_closed_fn hqwc.2 hmem_fn
  let sl := slices.getD idx #[]
  have hins_wf : Instr.wf P.fns
      { P.fns[idx] with entry := 0, codeLen := UInt32.ofNat sl.size } sl[k] = true := by
    obtain ⟨_, _, hwfr0⟩ := hsw idx hidx
    have hk_add : k < 0 + sl.size := by rw [Nat.zero_add]; exact hk_sl
    obtain ⟨ins0, hg0, hiwf0⟩ := wfRange_getElem 0 sl.size k hwfr0 (Nat.zero_le _) hk_add
    have hins_eq : sl[k] = ins0 := by
      simp only [Array.getElem?_eq_getElem hk_sl] at hg0
      exact Option.some.inj hg0
    rwa [hins_eq]
  have he_eq : Q'.fns[idx].entry = Q.fns[idx].entry := by simp only [hfns_eq]
  have hget_P : Q.code[s.pc]? = some (reloc0 sl[k] Q.fns[idx].entry.toNat) := by
    rw [hspc]; exact hgetQ
  have hsl'_k : (slices'.getD idx #[])[k]'hk_sl' =
      if sl.size ≤ 1 then sl[k] else
        match jmpTgtLocal? 0 sl.size sl[k] with
        | some tOff => jmpSetTgt sl[k] (UInt32.ofNat (0 + chaseLocal 0 sl tOff))
        | none => sl[k] := by
    have hsl_eq : slices'.getD idx #[] = optThread0 sl := by
      rw [array_getD_lt _ #[] (by simp [slices', hsz, hidx]), Array.getElem_map,
        ← array_getD_lt slices #[] (by omega)]
    have hel : (slices'.getD idx #[])[k]'hk_sl' =
        (optThread0 sl)[k]'(by rw [optThread0_size]; exact hk_sl) := by
      simp only [hsl_eq]
    rw [hel]
    unfold optThread0
    split
    · rfl
    · exact threadLocalJmps_get 0 sl hk_sl
  generalize hins_def : sl[k] = ins at hins_wf hget_P hsl'_k ⊢
  by_cases h_trap : ins = .trap
  · subst h_trap
    have htrap : AVM.step Q s = .trap := by
      rw [AVM.step, hget_P]
      dsimp only [reloc0, instrTgt?, AVM.dstep, Instr.sem]
    exact absurd hrun (run_step_trap htrap n rs m')
  by_cases h_ret : ∃ resBase, ins = .ret resBase
  · rcases h_ret with ⟨resBase, rfl⟩
    have hsQ : AVM.step Q s = AVM.dstep Q (Instr.ret resBase).sem s := by
      rw [AVM.step, hget_P]; dsimp only [reloc0, instrTgt?]
    have hsQ' : AVM.step Q' s = AVM.dstep Q' (Instr.ret resBase).sem s := by
      have hthis : (slices'.getD idx #[])[k]'hk_sl' = .ret resBase := by
        rw [hsl'_k]; dsimp only [jmpTgtLocal?, instrTgt?]
        by_cases hle : sl.size ≤ 1 <;> simp only [hle, ↓reduceIte]
      have hcode' : Q'.code[s.pc]? = some (.ret resBase) := by
        rw [hspc, ← he_eq, hgetQ', hthis]; dsimp only [reloc0, instrTgt?]
      rw [AVM.step, hcode']
    rcases hs_stk : s.stk with _ | ⟨sf, rest⟩
    · dsimp only [AVM.dstep, Instr.sem] at hsQ hsQ'
      rw [hs_stk] at hsQ hsQ'
      cases n with
      | zero => cases hrun
      | succ m =>
        dsimp only [AVM.run] at hrun; rw [hsQ] at hrun
        injection hrun with hrs hmem_eq
        refine ⟨1, ?_⟩
        rw [show (1 : Nat) = 0 + 1 from rfl]; dsimp only [AVM.run]; rw [hsQ', hrs, hmem_eq]
    · dsimp only [AVM.dstep, Instr.sem] at hsQ hsQ'
      rw [hs_stk] at hsQ hsQ'
      obtain ⟨cIdx, rk, hcidx, hrk, hsf_pc, hsf_len, hsf_rc⟩ :=
        hstk sf (by rw [hs_stk]; exact List.mem_cons_self)
      obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsQ n rs m' hrun
      have hvs1 : ValidState0 Q
          { pc := sf.pc, frame := AVM.writeSlice sf.frame sf.retBase.toNat
              (AVM.readSlice s.frame resBase.toNat s.retCount),
            retCount := sf.retCount, mem := s.mem, stk := rest } :=
        ⟨cIdx, rk, hcidx, hrk, hsf_pc, by dsimp only; rw [writeSlice_length]; exact hsf_len,
          hsf_rc, fun x hx =>
            hstk x (by dsimp only at hx; rw [hs_stk]; exact List.mem_cons_of_mem _ hx)⟩
      obtain ⟨n', hn'⟩ := packSlicesZero_thread_aux hwf slices hsz htot_lt hsw n1 _ hvs1 hrun1
      exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hsQ']; exact hn'⟩
  by_cases h_call : ∃ fnIdx argBase retBase, ins = .call fnIdx argBase retBase
  · rcases h_call with ⟨fnIdx, argBase, retBase, rfl⟩
    have hsQ : AVM.step Q s = AVM.dstep Q (Instr.call fnIdx argBase retBase).sem s := by
      rw [AVM.step, hget_P]; dsimp only [reloc0, instrTgt?]
    have hsQ' : AVM.step Q' s = AVM.dstep Q' (Instr.call fnIdx argBase retBase).sem s := by
      have hthis : (slices'.getD idx #[])[k]'hk_sl' = .call fnIdx argBase retBase := by
        rw [hsl'_k]; dsimp only [jmpTgtLocal?, instrTgt?]
        by_cases hle : sl.size ≤ 1 <;> simp only [hle, ↓reduceIte]
      have hcode' : Q'.code[s.pc]? = some (.call fnIdx argBase retBase) := by
        rw [hspc, ← he_eq, hgetQ', hthis]; dsimp only [reloc0, instrTgt?]
      rw [AVM.step, hcode']
    dsimp only [AVM.dstep, Instr.sem] at hsQ hsQ'
    rw [hfns_eq] at hsQ'
    have hlt_c : fnIdx.toNat < P.fns.size := by
      dsimp only [Instr.wf] at hins_wf
      rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hins_wf; cases hins_wf
    have hlt_cq : fnIdx.toNat < Q.fns.size := hfns_q ▸ hlt_c
    have hcmem : Q.fns[fnIdx.toNat] ∈ Q.fns.toList := List.getElem_mem (by simpa using hlt_cq)
    obtain ⟨_, hcl_c, _, har_c, _⟩ := prog_wf_fn_props hqwc.1 hcmem
    have hcf_q : Q.fns[fnIdx.toNat]? = some Q.fns[fnIdx.toNat] :=
      Array.getElem?_eq_getElem hlt_cq
    rw [hcf_q] at hsQ hsQ'
    obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsQ n rs m' hrun
    have hspc_q : s.pc = Q.fns[idx].entry.toNat + k := hspc
    have hk_q' : k < Q.fns[idx].codeLen.toNat := hk_q
    have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega) hget_P rfl
    have hk1 : k + 1 < Q.fns[idx].codeLen.toNat := by omega
    have hvs1 : ValidState0 Q
        { pc := Q.fns[fnIdx.toNat].entry.toNat,
          frame := AVM.initFrame Q.fns[fnIdx.toNat].numSlots.toNat
            (AVM.readSlice s.frame argBase.toNat Q.fns[fnIdx.toNat].arity.toNat),
          retCount := Q.fns[fnIdx.toNat].retCount.toNat, mem := s.mem,
          stk := { pc := s.pc + 1, frame := s.frame, retCount := s.retCount,
                   retBase := retBase } :: s.stk } :=
      ⟨fnIdx.toNat, 0, hlt_cq, hcl_c, by simp,
        by dsimp only; simp [AVM.initFrame]; omega,
        by simp, fun x hx => by
          dsimp only at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨idx, k + 1, hidx_q, hk1, by dsimp only; omega, hflen, hrc⟩
          · exact hstk x hx'⟩
    obtain ⟨n', hn'⟩ := packSlicesZero_thread_aux hwf slices hsz htot_lt hsw n1 _ hvs1 hrun1
    exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hsQ']; exact hn'⟩
  by_cases h_callTbl : ∃ tblIdx idxSlot argBase retBase arity retCount,
      ins = .callTable tblIdx idxSlot argBase retBase arity retCount
  · rcases h_callTbl with ⟨tblIdx, idxSlot, argBase, retBase, arity, retCount, rfl⟩
    have hsQ : AVM.step Q s =
        AVM.dstep Q (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem s := by
      rw [AVM.step, hget_P]; dsimp only [reloc0, instrTgt?]
    have hsQ' : AVM.step Q' s =
        AVM.dstep Q' (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem s := by
      have hthis : (slices'.getD idx #[])[k]'hk_sl' =
          .callTable tblIdx idxSlot argBase retBase arity retCount := by
        rw [hsl'_k]; dsimp only [jmpTgtLocal?, instrTgt?]
        by_cases hle : sl.size ≤ 1 <;> simp only [hle, ↓reduceIte]
      have hcode' : Q'.code[s.pc]? =
          some (.callTable tblIdx idxSlot argBase retBase arity retCount) := by
        rw [hspc, ← he_eq, hgetQ', hthis]; dsimp only [reloc0, instrTgt?]
      rw [AVM.step, hcode']
    dsimp only [AVM.dstep, Instr.sem] at hsQ hsQ'
    rw [hct_q] at hsQ; rw [hfns_eq, hct_q'] at hsQ'
    by_cases hv32 : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32
    · simp only [hv32, ↓reduceIte] at hsQ hsQ'
      cases htbl : P.callTables[tblIdx.toNat]? with
      | none => rw [htbl] at hsQ; exact absurd hrun (run_step_trap hsQ n rs m')
      | some tbl =>
        rw [htbl] at hsQ hsQ'; dsimp only at hsQ hsQ'
        cases hfi : tbl[(AVM.frameGet s.frame idxSlot).toNat]? with
        | none => rw [hfi] at hsQ; exact absurd hrun (run_step_trap hsQ n rs m')
        | some fnIdx =>
          rw [hfi] at hsQ hsQ'; dsimp only at hsQ hsQ'
          cases hcf_q : Q.fns[fnIdx.toNat]? with
          | none => rw [hcf_q] at hsQ; exact absurd hrun (run_step_trap hsQ n rs m')
          | some cfn =>
            rw [hcf_q] at hsQ hsQ'; dsimp only at hsQ hsQ'
            by_cases hsig : (cfn.arity == arity && cfn.retCount == retCount) = true
            · simp only [hsig, ↓reduceIte] at hsQ hsQ'
              have hlt_cq : fnIdx.toNat < Q.fns.size := by
                rcases Nat.lt_or_ge fnIdx.toNat Q.fns.size with h | h
                · exact h
                · rw [Array.getElem?_eq_none h] at hcf_q; cases hcf_q
              have hcfn_eq : Q.fns[fnIdx.toNat] = cfn := by
                simpa [Array.getElem?_eq_getElem hlt_cq] using hcf_q
              have hcmem : Q.fns[fnIdx.toNat] ∈ Q.fns.toList :=
                List.getElem_mem (by simpa using hlt_cq)
              obtain ⟨_, hcl_c, _, _, _⟩ := prog_wf_fn_props hqwc.1 hcmem
              obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsQ n rs m' hrun
              have hspc_q : s.pc = Q.fns[idx].entry.toNat + k := hspc
              have hk_q' : k < Q.fns[idx].codeLen.toNat := hk_q
              have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega) hget_P rfl
              have hk1 : k + 1 < Q.fns[idx].codeLen.toNat := by omega
              have hvs1 : ValidState0 Q
                  { pc := cfn.entry.toNat,
                    frame := AVM.initFrame cfn.numSlots.toNat
                      (AVM.readSlice s.frame argBase.toNat cfn.arity.toNat),
                    retCount := cfn.retCount.toNat, mem := s.mem,
                    stk := { pc := s.pc + 1, frame := s.frame, retCount := s.retCount,
                             retBase := retBase } :: s.stk } :=
                ⟨fnIdx.toNat, 0, hlt_cq, hcl_c, by simp [hcfn_eq],
                  by dsimp only; simp [AVM.initFrame, ← hcfn_eq]; omega,
                  by simp [hcfn_eq], fun x hx => by
                    dsimp only at hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact ⟨idx, k + 1, hidx_q, hk1, by dsimp only; omega, hflen, hrc⟩
                    · exact hstk x hx'⟩
              obtain ⟨n', hn'⟩ :=
                packSlicesZero_thread_aux hwf slices hsz htot_lt hsw n1 _ hvs1 hrun1
              exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hsQ']; exact hn'⟩
            · simp only [hsig] at hsQ
              exact absurd hrun (run_step_trap hsQ n rs m')
    · simp only [hv32, ↓reduceIte] at hsQ; exact absurd hrun (run_step_trap hsQ n rs m')
  have hnoCall : ∀ fn a r, ins ≠ .call fn a r := fun fn a r h => h_call ⟨fn, a, r, h⟩
  have hnoCallTbl : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc :=
    fun t i a r ar rc h => h_callTbl ⟨t, i, a, r, ar, rc, h⟩
  have hnoRet : ∀ r, ins ≠ .ret r := fun r h => h_ret ⟨r, h⟩
  have hnoTrap : ins ≠ .trap := h_trap
  cases ht : instrTgt? ins with
  | none =>
    have hjn : jmpTgtLocal? 0 sl.size ins = none := by unfold jmpTgtLocal?; rw [ht]
    have hsl'_eq : (slices'.getD idx #[])[k]'(by omega) = ins := by
      rw [hsl'_k, hjn]; split <;> rfl
    have hsQ : AVM.step Q s = AVM.dstep Q ins.sem s := by
      rw [AVM.step, hget_P]; dsimp only [reloc0]; rw [ht]
    have hsQ' : AVM.step Q' s = AVM.dstep Q' ins.sem s := by
      have hcode' : Q'.code[s.pc]? = some ins := by
        rw [hspc, ← he_eq, hgetQ', hsl'_eq]; dsimp only [reloc0]; rw [ht]
      rw [AVM.step, hcode']
    have hnt_ins : ins.isTerminator = false := isTerminator_false_of_nonCtrl ht hnoRet hnoTrap
    have hsp_eq : Q'.evalSp s.pc (s.stk.map (·.pc)) = Q.evalSp s.pc (s.stk.map (·.pc)) := by
      unfold Prog.evalSp; rw [hfns_eq]; rfl
    rcases dstep_nonCtrl Q Q' ins ht hnoCall hnoCallTbl hnoRet hnoTrap s s rfl rfl hsp_eq with
      ⟨ht1, _⟩ | ⟨f1, m1, hd1, hd2⟩
    · exact absurd hrun (run_step_trap (by rw [hsQ, ht1]) n rs m')
    · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
      have hspc_q : s.pc = Q.fns[idx].entry.toNat + k := hspc
      have hk_q' : k < Q.fns[idx].codeLen.toNat := hk_q
      have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega) hget_P
        (by dsimp only [reloc0]; rw [ht]; exact hnt_ins)
      have hk1 : k + 1 < Q.fns[idx].codeLen.toNat := by omega
      have hfl1 : f1.length = Q.fns[idx].numSlots.toNat := by
        have := dstep_instr_frame_length hnoCall hnoCallTbl hnoRet hd1; simpa [hflen] using this
      have hvs1 : ValidState0 Q { s with pc := s.pc + 1, frame := f1, mem := m1 } :=
        ⟨idx, k + 1, hidx_q, hk1, by dsimp only; omega, hfl1, hrc, hstk⟩
      obtain ⟨n', hn'⟩ := packSlicesZero_thread_aux hwf slices hsz htot_lt hsw n1 _ hvs1 hrun1
      exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hsQ', hd2]; exact hn'⟩
  | some tgt =>
    have ⟨_, hlt_t⟩ := jmpTgtLocal?_wf hins_wf ht
    simp only [UInt32.toNat_zero, UInt32.toNat_ofNat'] at hlt_t
    have hmod_le := Nat.mod_le sl.size (2 ^ 32)
    have hlt_sl : tgt.toNat < sl.size := by omega
    have hjt : jmpTgtLocal? 0 sl.size ins = some tgt.toNat := by
      have h := jmpTgtLocal?_of_instrTgt? (len := sl.size) ht (Nat.zero_le _)
        (by rw [Nat.sub_zero]; exact hlt_sl)
      rwa [Nat.sub_zero] at h
    let tgtNew := if sl.size ≤ 1 then tgt.toNat else chaseLocal 0 sl tgt.toNat
    have htnew_lt : tgtNew < sl.size := by
      dsimp only [tgtNew]; split
      · exact hlt_sl
      · exact chaseLocal_lt sl tgt.toNat hlt_sl
    have hsl'_eq : (slices'.getD idx #[])[k]'hk_sl' =
        jmpSetTgt ins (UInt32.ofNat tgtNew) := by
      rw [hsl'_k, hjt]; dsimp only [tgtNew]; split
      · exact (jmpSetTgt_self_nat ht).symm
      · simp
    let t1 := UInt32.ofNat (Q.fns[idx].entry.toNat + tgt.toNat)
    let t2 := UInt32.ofNat (Q.fns[idx].entry.toNat + tgtNew)
    have hle_sum : prefixSliceSum slices (idx + 1) ≤ prefixSliceSum slices P.fns.size :=
      prefixSliceSum_mono slices (idx + 1) P.fns.size (by omega)
    simp only [prefixSliceSum] at hle_sum
    have he := (hper_q idx hidx).1
    change Q.fns[idx].entry.toNat = prefixSliceSum slices idx at he
    have hcl_q' : Q.fns[idx].codeLen.toNat = (slices.getD idx #[]).size := hcl_q
    have hlt_sl' : tgt.toNat < (slices.getD idx #[]).size := hlt_sl
    have htnew_lt' : tgtNew < (slices.getD idx #[]).size := htnew_lt
    have ht1_nat : t1.toNat = Q.fns[idx].entry.toNat + tgt.toNat := by
      dsimp only [t1]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have ht2_nat : t2.toNat = Q.fns[idx].entry.toNat + tgtNew := by
      dsimp only [t2]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h_reloc_orig : reloc0 ins Q.fns[idx].entry.toNat = jmpSetTgt ins t1 := by
      dsimp only [reloc0, t1]; rw [ht]
    have h_reloc_new : reloc0 (jmpSetTgt ins (UInt32.ofNat tgtNew)) Q'.fns[idx].entry.toNat =
        jmpSetTgt ins t2 := by
      have ht' := jmpSetTgt_instrTgt? ht (t1 := UInt32.ofNat tgtNew)
      have hmod_lt : tgtNew < 2 ^ 32 := by omega
      dsimp only [reloc0]; rw [ht']; dsimp only; rw [jmpSetTgt_twice, he_eq]
      congr 1; apply UInt32.toNat.inj
      simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hmod_lt, t2]
    have hsQ : AVM.step Q s = AVM.dstep Q (jmpSetTgt ins t1).sem s := by
      rw [AVM.step, hget_P, h_reloc_orig]
    have hsQ' : AVM.step Q' s = AVM.dstep Q' (jmpSetTgt ins t2).sem s := by
      have hcode' : Q'.code[s.pc]? = some (jmpSetTgt ins t2) := by
        rw [hspc, ← he_eq, hgetQ', hsl'_eq, h_reloc_new]
      rw [AVM.step, hcode']
    have ht_jmp1 : instrTgt? (jmpSetTgt ins t1) = some t1 := jmpSetTgt_instrTgt? ht
    rcases dstep_jmpSetTgt Q Q' (jmpSetTgt ins t1) t2 ht_jmp1 s s rfl rfl with
      ⟨htrap1, _⟩ | ⟨f1, ⟨hd1, hd2⟩ | ⟨hnt, hd1, hd2⟩⟩
    · exact absurd hrun (run_step_trap (by rw [hsQ, htrap1]) n rs m')
    · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
      have hfl1 : f1.length = Q.fns[idx].numSlots.toNat := by
        obtain ⟨hnc1, hnct1, hnr1⟩ := jmpSetTgt_ne_ctrl (t1 := t1) ht
        have := dstep_instr_frame_length hnc1 hnct1 hnr1 hd1; simpa [hflen] using this
      have hrun_chase : ∃ n2 ≤ n1,
          AVM.run Q n2 { s with pc := t2.toNat, frame := f1 } = .done rs m' := by
        rw [ht2_nat]
        dsimp only [tgtNew]
        split
        · exact ⟨n1, Nat.le_refl n1, by rw [← ht1_nat]; exact hrun1⟩
        · obtain ⟨n2, hn2, hrc2⟩ :=
            chaseLocal_go_run slices htot_lt hsw hidx tgt.toNat (min sl.size 64)
              tgt.toNat hlt_sl n1 { s with pc := t1.toNat, frame := f1 }
              (by rw [array_getD_lt _ default hidx_q]; exact ht1_nat) hrun1
          rw [array_getD_lt _ default hidx_q] at hrc2
          exact ⟨n2, hn2, by dsimp only [chaseLocal, sl]; exact hrc2⟩
      obtain ⟨n2, hn2, hrun2⟩ := hrun_chase
      have hvs2 : ValidState0 Q { s with pc := t2.toNat, frame := f1 } :=
        ⟨idx, tgtNew, hidx_q, by omega, ht2_nat, hfl1, hrc, hstk⟩
      have hlt_n : n2 < n1 + 1 := Nat.lt_succ_of_le hn2
      obtain ⟨n', hn'⟩ := packSlicesZero_thread_aux hwf slices hsz htot_lt hsw n2 _ hvs2 hrun2
      rw [jmpSetTgt_twice] at hd2
      exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hsQ', hd2]; exact hn'⟩
    · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
      have hnt_ins : (jmpSetTgt ins t1).isTerminator = false := by
        rw [← isTerm_eq_isTerminator]; exact hnt
      have hspc_q : s.pc = Q.fns[idx].entry.toNat + k := hspc
      have hk_q' : k < Q.fns[idx].codeLen.toNat := hk_q
      have hget_P' : Q.code[s.pc]? = some (jmpSetTgt ins t1) := by
        rw [h_reloc_orig] at hget_P; exact hget_P
      have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega)
        hget_P' hnt_ins
      have hk1 : k + 1 < Q.fns[idx].codeLen.toNat := by omega
      have hfl1 : f1.length = Q.fns[idx].numSlots.toNat := by
        obtain ⟨hnc1, hnct1, hnr1⟩ := jmpSetTgt_ne_ctrl (t1 := t1) ht
        have := dstep_instr_frame_length hnc1 hnct1 hnr1 hd1; simpa [hflen] using this
      have hvs1 : ValidState0 Q { s with pc := s.pc + 1, frame := f1 } :=
        ⟨idx, k + 1, hidx_q, hk1, by dsimp only; omega, hfl1, hrc, hstk⟩
      obtain ⟨n', hn'⟩ := packSlicesZero_thread_aux hwf slices hsz htot_lt hsw n1 _ hvs1 hrun1
      rw [jmpSetTgt_twice] at hd2
      exact ⟨n' + 1, by dsimp only [AVM.run]; rw [hsQ', hd2]; exact hn'⟩
termination_by n

public theorem packSlicesZero_thread_sound {P : Prog} (hwf : P.wf = true)
    (slices : Array (Array Instr)) (hsz : slices.size = P.fns.size)
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    {fn : String} {args : List UInt64} {m m' : Mem 64} {n : Nat} {rs : List UInt64}
    (hrun : AVM.run (packSlicesFor P slices) n
      (AVM.init (packSlicesFor P slices) fn args m) = .done rs m') :
    let slices' := slices.map optThread0
    ∃ n', AVM.run (packSlicesFor P slices') n'
      (AVM.init (packSlicesFor P slices') fn args m) = .done rs m' := by
  intro slices'
  let Q := packSlicesFor P slices
  let Q' := packSlicesFor P slices'
  have htot_lt' : prefixSliceSum slices' P.fns.size < 2 ^ 32 := by
    rw [map_optThread0_prefix slices P.fns.size (by omega)]; exact htot_lt
  obtain ⟨hfn_q, _, hcsz_q, _⟩ := packSlicesFor_props P slices htot_lt
  obtain ⟨hfn_q', _, hcsz_q', _⟩ := packSlicesFor_props P slices' htot_lt'
  have hfns_eq : Q'.fns = Q.fns := map_optThread0_fns_eq slices hsz htot_lt
  have hfind_eq : Q'.findFn fn = Q.findFn fn := by
    unfold Prog.findFn; rw [hfn_q', hfn_q]
  have hcsz_eq : Q'.code.size = Q.code.size := by
    rw [hcsz_q', hcsz_q, map_optThread0_prefix slices P.fns.size (by omega)]
  have hinit : AVM.init Q' fn args m = AVM.init Q fn args m := by
    unfold AVM.init; rw [hfind_eq, hfns_eq, hcsz_eq]
  rw [hinit]
  change AVM.run Q n (AVM.init Q fn args m) = .done rs m' at hrun
  unfold AVM.init at hrun
  cases hf : Q.findFn fn with
  | none =>
    simp only [hf] at hrun
    have htrap : AVM.step Q { pc := Q.code.size, frame := [], retCount := 0, mem := m, stk := [] } =
        .trap := by unfold AVM.step; rw [Array.getElem?_eq_none (Nat.le_refl _)]
    exact absurd hrun (run_step_trap htrap n rs m')
  | some idx =>
    simp only [hf] at hrun
    cases hg : Q.fns[idx]? with
    | none =>
      simp only [hg] at hrun
      have htrap :
          AVM.step Q { pc := Q.code.size, frame := [], retCount := 0, mem := m, stk := [] } =
          .trap := by unfold AVM.step; rw [Array.getElem?_eq_none (Nat.le_refl _)]
      exact absurd hrun (run_step_trap htrap n rs m')
    | some fnInfo =>
      have hidx_q : idx < Q.fns.size := by
        rcases Nat.lt_or_ge idx Q.fns.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hg; cases hg
      have hfn_eq : Q.fns[idx] = fnInfo := by
        simpa [Array.getElem?_eq_getElem hidx_q] using hg
      have hqwc := packSlicesZero_wf_closed hwf slices htot_lt hsw
      have hmem_fn : Q.fns[idx] ∈ Q.fns.toList := List.getElem_mem (by simpa using hidx_q)
      obtain ⟨_, hcl_pos, _, _, _⟩ := prog_wf_fn_props hqwc.1 hmem_fn
      simp only [hg] at hrun
      dsimp only [AVM.init]; rw [hf]; dsimp only; rw [hg]; dsimp only
      have hvs0 : ValidState0 Q
          ⟨fnInfo.entry.toNat, AVM.initFrame fnInfo.numSlots.toNat args,
            fnInfo.retCount.toNat, m, []⟩ :=
        ⟨idx, 0, hidx_q, hcl_pos, by simp [hfn_eq], by simp [AVM.initFrame, hfn_eq]; omega,
          by simp [hfn_eq], fun _ hx => nomatch hx⟩
      exact packSlicesZero_thread_aux hwf slices hsz htot_lt hsw n _ hvs0 hrun

end LeanQbe.T.FastInterp
