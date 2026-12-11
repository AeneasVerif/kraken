/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CleanJmpLemmas
public import LeanQbe.T.FastInterp.CleanJmpThreadLemmas

/-!
# CFG Cleanup Validator & `cleanProgJmps` Soundness (`FastInterp.CleanJmpCfgLemmas`)

Completes the `0`-sorry `<= std3` semantics preservation proof for `Fuse.cleanProgJmps`:
- Decidable `checkCfgStep` analyzer & single-round CFG simulation (`packSlicesZero_cfgStep_sound`)
  unifying dropped `.jmp (k+1)`, inverted `cond (k+2); .jmp E` pairs, block pruning/chain layout,
  and identity fallback.
- Full composition across `initSlices0`, round 1, and round 2 yielding `cleanProgJmps_fn_spec`
  and `cleanProgJmps_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. `invertCond?` & `checkCfgStep` Properties -/

private theorem invertCond?_jmpSetTgt {ins inv : Instr} {t0 t1 : UInt32}
    (h : invertCond? ins t0 = some inv) :
    invertCond? ins t1 = some (jmpSetTgt inv t1) ∧ instrTgt? inv = some t0 := by
  cases ins with
  | jnz c _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | jeqI a imm _ =>
    simp only [invertCond?] at h ⊢
    by_cases himm : (imm == 0) = true
    · simp only [himm, ↓reduceIte] at h ⊢; cases h; simp [jmpSetTgt, instrTgt?]
    · simp only [himm, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h; simp [jmpSetTgt, instrTgt?]
  | jneI a imm _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | jeq a b _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | jne a b _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | jult a b _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | juge a b _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | jtst a imm _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | jntst a imm _ => cases h; simp [invertCond?, jmpSetTgt, instrTgt?]
  | _ => cases h

private theorem remapLocal_eq_of_eq {o2n : Array Nat} {len : Nat} (hsz : o2n.size = len)
    (ins : Instr) :
    remapLocal o2n 0 ins =
      match jmpTgtLocal? 0 len ins with
      | some tOff => jmpSetTgt ins (UInt32.ofNat (o2n.getD tOff tOff))
      | none => ins := by
  unfold remapLocal
  rw [hsz]
  cases jmpTgtLocal? 0 len ins with
  | none => rfl
  | some tOff => simp only [Nat.zero_add]

public inductive FnCfgRel (fns : Array FnInfo) (fn : FnInfo)
    (sl sl' : Array Instr) : Prop where
  | id (heq : sl' = sl)
  | chk (o2n : Array Nat) (reach invPair : Array Bool)
      (hchk : checkCfgStep fns fn sl sl' o2n reach invPair = true)

private theorem peepholeJmpCleanupChecked_rel (fns : Array FnInfo) (fn : FnInfo)
    (sl : Array Instr) : FnCfgRel fns fn sl (peepholeJmpCleanupChecked fns fn sl) := by
  unfold peepholeJmpCleanupChecked
  dsimp only
  split
  · exact FnCfgRel.id rfl
  · split
    · next hchk => exact FnCfgRel.chk _ _ _ hchk
    · exact FnCfgRel.id rfl

private theorem pruneAndChainLayoutChecked_rel (fns : Array FnInfo) (fn : FnInfo)
    (sl : Array Instr) : FnCfgRel fns fn sl (pruneAndChainLayoutChecked fns fn sl) := by
  unfold pruneAndChainLayoutChecked
  dsimp only
  split
  · exact FnCfgRel.id rfl
  · split
    · next hchk => exact FnCfgRel.chk _ _ _ hchk
    · exact FnCfgRel.id rfl

private theorem checkCfgStep_invBranch {slice out : Array Instr} {o2n : Array Nat}
    {reach invPair : Array Bool} {k : Nat} (nextIns : Instr)
    (hm : (match nextIns with
      | .jmp tgtE =>
        let eOff := tgtE.toNat
        eOff < slice.size && eOff != k + 1 && reach.getD eOff false &&
        notInvSecond invPair eOff &&
        let eNew := o2n.getD eOff out.size
        eNew < out.size &&
        match invertCond? slice[k]! (UInt32.ofNat eNew) with
        | some inv => out[o2n.getD k out.size]! == inv
        | none => false
      | _ => false) = true) :
    ∃ tgtE, nextIns = .jmp tgtE ∧
      let eOff := tgtE.toNat
      eOff < slice.size ∧ eOff ≠ k + 1 ∧ reach.getD eOff false = true ∧
      notInvSecond invPair eOff = true ∧
      let eNew := o2n.getD eOff out.size
      eNew < out.size ∧
      match invertCond? slice[k]! (UInt32.ofNat eNew) with
      | some inv => out[o2n.getD k out.size]! = inv
      | none => False := by
  cases nextIns with
  | jmp tgtE =>
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hm
    rcases hm with ⟨⟨⟨⟨he1, he2⟩, he3⟩, he4⟩, he5, hinv_m⟩
    refine ⟨tgtE, rfl, he1, he2, he3, he4, he5, ?_⟩
    generalize hic :
      invertCond? slice[k]! (UInt32.ofNat (o2n.getD tgtE.toNat out.size)) = ic? at hinv_m ⊢
    cases ic? with
    | none => cases hinv_m
    | some inv =>
      simp only [beq_iff_eq] at hinv_m
      exact hinv_m
  | _ => exact False.elim (Bool.false_ne_true hm)

private theorem checkCfgStep_dropBranch {slice out : Array Instr} {o2n : Array Nat}
    {reach : Array Bool} {k j : Nat} (ins : Instr)
    (hdrop : (match ins with
      | .jmp tgt =>
        k + 1 < slice.size && tgt.toNat == k + 1 &&
        reach.getD (k + 1) false && o2n.getD (k + 1) out.size == j
      | _ => false) = true) :
    ∃ tgt, ins = .jmp tgt ∧
      k + 1 < slice.size ∧ tgt.toNat = k + 1 ∧
      reach.getD (k + 1) false = true ∧ o2n.getD (k + 1) out.size = j := by
  cases ins with
  | jmp tgt =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdrop
    exact ⟨tgt, rfl, hdrop.1.1.1, hdrop.1.1.2, hdrop.1.2, hdrop.2⟩
  | _ => exact False.elim (Bool.false_ne_true hdrop)

private theorem checkCfgStep_header {fns : Array FnInfo} {fn : FnInfo}
    {slice out : Array Instr} {o2n : Array Nat} {reach invPair : Array Bool}
    (hchk : checkCfgStep fns fn slice out o2n reach invPair = true) :
    0 < slice.size ∧ 0 < out.size ∧ out.size ≤ slice.size ∧
    o2n.size = slice.size ∧ reach.size = slice.size ∧ invPair.size = slice.size ∧
    reach.getD 0 false = true ∧ o2n.getD 0 1 = 0 ∧
    isTerm (out.getD (out.size - 1) .trap) = true ∧
    wfRange out fns { fn with entry := 0, codeLen := UInt32.ofNat out.size } 0 out.size = true ∧
    ∀ k, k < slice.size → reach.getD k false = true → notInvSecond invPair k = true →
      let j := o2n.getD k out.size
      j < out.size ∧
      if invPair.getD k false then
        k + 2 < slice.size ∧ invPair.getD (k + 1) false = false ∧
        j + 1 < out.size ∧ reach.getD (k + 2) false = true ∧
        o2n.getD (k + 2) out.size = j + 1 ∧
        jmpTgtLocal? 0 slice.size slice[k]! = some (k + 2) ∧
        ∃ tgtE, slice[k + 1]! = .jmp tgtE ∧
          let eOff := tgtE.toNat
          eOff < slice.size ∧ eOff ≠ k + 1 ∧ reach.getD eOff false = true ∧
          notInvSecond invPair eOff = true ∧
          let eNew := o2n.getD eOff out.size
          eNew < out.size ∧
          match invertCond? slice[k]! (UInt32.ofNat eNew) with
          | some inv => out[j]! = inv
          | none => False
      else
        let ins := slice[k]!
        (∃ tgt, ins = .jmp tgt ∧
          k + 1 < slice.size ∧ tgt.toNat = k + 1 ∧
          reach.getD (k + 1) false = true ∧ o2n.getD (k + 1) out.size = j) ∨
        ((match jmpTgtLocal? 0 slice.size ins with
          | some tOff =>
            tOff < slice.size ∧ reach.getD tOff false = true ∧
            notInvSecond invPair tOff = true ∧ o2n.getD tOff out.size < out.size
          | none => True) ∧
         (if isTerm ins then True
          else k + 1 < slice.size ∧ reach.getD (k + 1) false = true ∧
            j + 1 < out.size ∧ o2n.getD (k + 1) out.size = j + 1) ∧
         out[j]! = remapLocal o2n 0 ins) := by
  unfold checkCfgStep at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hall⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  rw [allBelow_iff] at hall
  intro k hk hr hn
  have hk_step := hall k hk
  simp only [hr, hn, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk_step
  by_cases hjlt : o2n.getD k out.size < out.size
  · simp only [hjlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk_step
    refine ⟨hjlt, ?_⟩
    by_cases hinv : invPair.getD k false = true
    · simp only [hinv, ↓reduceIte]
      simp only [hinv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq, decide_eq_true_eq] at hk_step
      rcases hk_step with ⟨⟨⟨⟨⟨⟨hk2, hni⟩, hj1⟩, hr2⟩, ho2⟩, hjt⟩, hm⟩
      exact ⟨hk2, hni, hj1, hr2, ho2, hjt, checkCfgStep_invBranch slice[k + 1]! hm⟩
    · have hinv_f : invPair.getD k false = false := Bool.eq_false_iff.mpr hinv
      simp only [hinv_f, Bool.false_eq_true, ↓reduceIte] at hk_step ⊢
      by_cases hdrop : (match slice[k]! with
          | .jmp tgt =>
            k + 1 < slice.size && tgt.toNat == k + 1 &&
            reach.getD (k + 1) false && o2n.getD (k + 1) out.size == o2n.getD k out.size
          | _ => false) = true
      · exact Or.inl (checkCfgStep_dropBranch slice[k]! hdrop)
      · right
        have hk_else : ((out[o2n.getD k out.size]! == remapLocal o2n 0 slice[k]! &&
            match jmpTgtLocal? 0 slice.size slice[k]! with
            | some tOff =>
              decide (tOff < slice.size) && reach.getD tOff false &&
                notInvSecond invPair tOff && decide (o2n.getD tOff out.size < out.size)
            | none => true) &&
            if isTerm slice[k]! = true then true else
              decide (k + 1 < slice.size) && reach.getD (k + 1) false &&
                decide (o2n.getD k out.size + 1 < out.size) &&
                o2n.getD (k + 1) out.size == o2n.getD k out.size + 1) = true := by
          let elim : ∀ {a b : Bool}, (if a = true then true else b) = true → ¬(a = true) →
              b = true := by
            intro a b h ha; cases a with | true => exact False.elim (ha rfl) | false => exact h
          refine elim hk_step (fun hm => hdrop ?_)
          cases hsk : slice[k]! <;> simp only [hsk] at hm ⊢ <;> exact hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hk_else
        rcases hk_else with ⟨⟨hrem, htgtOk⟩, hfallOk⟩
        refine ⟨?_, ?_, hrem⟩
        · cases hjmp : jmpTgtLocal? 0 slice.size slice[k]! <;> simp only [hjmp] at htgtOk
          · trivial
          · next tOff =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htgtOk
            exact ⟨htgtOk.1.1.1, htgtOk.1.1.2, htgtOk.1.2, htgtOk.2⟩
        · cases hterm : isTerm slice[k]! <;>
            simp only [hterm, Bool.false_eq_true, ↓reduceIte] at hfallOk ⊢
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfallOk
          exact ⟨hfallOk.1.1.1, hfallOk.1.1.2, hfallOk.1.2, hfallOk.2⟩
  · simp only [hjlt, decide_false, Bool.not_false, ↓reduceIte] at hk_step
    exact False.elim (Bool.false_ne_true hk_step)

public theorem fnCfgRel_size_le {fns : Array FnInfo} {fn : FnInfo} {sl sl' : Array Instr}
    (hrel : FnCfgRel fns fn sl sl') : sl'.size ≤ sl.size := by
  rcases hrel with rfl | ⟨_, _, _, hchk⟩
  · exact Nat.le_refl _
  · exact (checkCfgStep_header hchk).2.2.1

public theorem fnCfgRel_slice0Wf {fns : Array FnInfo} {fn : FnInfo} {sl sl' : Array Instr}
    (hsw : Slice0Wf fns fn sl) (hrel : FnCfgRel fns fn sl sl') : Slice0Wf fns fn sl' := by
  rcases hrel with rfl | ⟨_, _, _, hchk⟩
  · exact hsw
  · obtain ⟨_, hpos, _, _, _, _, _, _, hterm, hwf, _⟩ := checkCfgStep_header hchk
    exact ⟨hpos, hterm, hwf⟩

/-! ## 2. Local CFG Relation & Step Analysis -/

private inductive ValidLocCfg (fns : Array FnInfo) (fn : FnInfo) (sl sl' : Array Instr) :
    Nat → Nat → Prop where
  | id {k : Nat} (heq : sl' = sl) (hk : k < sl.size) :
      ValidLocCfg fns fn sl sl' k k
  | chk {k j : Nat} (o2n : Array Nat) (reach invPair : Array Bool)
      (hchk : checkCfgStep fns fn sl sl' o2n reach invPair = true)
      (hk : k < sl.size) (hj : j < sl'.size)
      (hreach : reach.getD k false = true)
      (hninv : notInvSecond invPair k = true)
      (ho2n : j = o2n.getD k sl'.size) :
      ValidLocCfg fns fn sl sl' k j

private theorem validLocCfg_zero {fns : Array FnInfo} {fn : FnInfo} {sl sl' : Array Instr}
    (hsw : Slice0Wf fns fn sl) (hrel : FnCfgRel fns fn sl sl') :
    ValidLocCfg fns fn sl sl' 0 0 := by
  rcases hrel with rfl | ⟨o2n, reach, invPair, hchk⟩
  · exact ValidLocCfg.id rfl hsw.1
  · obtain ⟨hn, hpos, _, ho2n_sz, _, _, hr0, ho0, _, _, _⟩ := checkCfgStep_header hchk
    have ho0' : o2n.getD 0 sl'.size = 0 := by
      have h0_lt : 0 < o2n.size := by omega
      rw [array_getD_lt o2n sl'.size h0_lt]
      rw [array_getD_lt o2n 1 h0_lt] at ho0
      exact ho0
    exact ValidLocCfg.chk o2n reach invPair hchk hn hpos hr0 rfl ho0'.symm

private theorem validLocCfg_lt {fns : Array FnInfo} {fn : FnInfo} {sl sl' : Array Instr}
    {k j : Nat} (h : ValidLocCfg fns fn sl sl' k j) : k < sl.size ∧ j < sl'.size := by
  cases h with
  | id heq hk => subst heq; exact ⟨hk, hk⟩
  | chk _ _ _ _ hk hj => exact ⟨hk, hj⟩

private inductive StepCfgCase (fns : Array FnInfo) (fn : FnInfo) (sl sl' : Array Instr)
    (k j : Nat) : Prop where
  | invPair (tgt0 tgtE : UInt32) (inv : Instr) (eOff eNew : Nat)
      (ht0 : instrTgt? sl[k]! = some tgt0)
      (ht0_eq : tgt0.toNat = k + 2)
      (hk2 : k + 2 < sl.size)
      (hj1 : j + 1 < sl'.size)
      (hsl_k1 : sl[k + 1]! = .jmp tgtE)
      (heOff : tgtE.toNat = eOff)
      (he_loc : ValidLocCfg fns fn sl sl' eOff eNew)
      (hf_loc : ValidLocCfg fns fn sl sl' (k + 2) (j + 1))
      (hinv : invertCond? sl[k]! (UInt32.ofNat eNew) = some inv)
      (hinv_eq : sl'[j]! = inv) :
      StepCfgCase fns fn sl sl' k j
  | dropped (tgt : UInt32)
      (hins : sl[k]! = .jmp tgt)
      (htgt : tgt.toNat = k + 1)
      (hnext : ValidLocCfg fns fn sl sl' (k + 1) j) :
      StepCfgCase fns fn sl sl' k j
  | norm
      (htgt_none : instrTgt? sl[k]! = none → sl'[j]! = sl[k]!)
      (htgt_some : ∀ tgt, instrTgt? sl[k]! = some tgt →
        ∃ tNew, ValidLocCfg fns fn sl sl' tgt.toNat tNew ∧
          sl'[j]! = jmpSetTgt sl[k]! (UInt32.ofNat tNew))
      (hfall : sl[k]!.isTerminator = false →
        ValidLocCfg fns fn sl sl' (k + 1) (j + 1)) :
      StepCfgCase fns fn sl sl' k j

private theorem slice0Wf_next_lt {fns : Array FnInfo} {fn : FnInfo} {sl : Array Instr}
    (hsw : Slice0Wf fns fn sl) {k : Nat} (hk : k < sl.size)
    (hnt : sl[k]!.isTerminator = false) : k + 1 < sl.size := by
  by_cases hlast : k = sl.size - 1
  · subst hlast
    have hterm : isTerm (sl.getD (sl.size - 1) .trap) = true := hsw.2.1
    rw [array_getD_lt sl .trap hk, isTerm_eq_isTerminator] at hterm
    rw [getElem!_pos sl (sl.size - 1) hk] at hnt
    rw [hnt] at hterm
    cases hterm
  · omega

private theorem locCfg_analyze {fns : Array FnInfo} {fn : FnInfo} {sl sl' : Array Instr}
    (hsw : Slice0Wf fns fn sl) {k j : Nat}
    (hloc : ValidLocCfg fns fn sl sl' k j) : StepCfgCase fns fn sl sl' k j := by
  cases hloc with
  | id heq hk =>
    subst sl'
    have hwf_k : sl[k]!.wf fns { fn with entry := 0, codeLen := UInt32.ofNat sl.size } = true := by
      obtain ⟨ins', hget, hw⟩ := wfRange_get 0 sl.size k hsw.2.2 hk
      rw [Nat.zero_add, Array.getElem?_eq_getElem hk] at hget
      cases hget
      simpa [getElem!_pos sl k hk] using hw
    refine StepCfgCase.norm (fun _ => rfl) (fun tgt ht => ?_) (fun hnt => ?_)
    · have hlt := jmpTgtLocal?_wf hwf_k ht
      simp only [UInt32.toNat_zero, Nat.zero_add, UInt32.toNat_ofNat'] at hlt
      have hmod := Nat.mod_le sl.size (2 ^ 32)
      have ht_lt : tgt.toNat < sl.size := by omega
      refine ⟨tgt.toNat, ValidLocCfg.id rfl ht_lt, ?_⟩
      rw [getElem!_pos sl k hk] at ht ⊢
      generalize sl[k] = ins at ht ⊢
      cases ins <;> simp only [instrTgt?] at ht <;> cases ht <;>
        simp [jmpSetTgt, UInt32.ofNat_toNat]
    · exact ValidLocCfg.id rfl (slice0Wf_next_lt hsw hk hnt)
  | chk o2n reach invPair hchk hk hj hr hn ho =>
    have hh := checkCfgStep_header hchk
    obtain ⟨_, hpos, _, ho2n_sz, _, _, _, _, _, _, hall⟩ := hh
    have hstep := hall k hk hr hn
    dsimp only at hstep
    rw [← ho] at hstep
    rcases hstep with ⟨_, hbr⟩
    by_cases hinv : invPair.getD k false = true
    · simp only [hinv, ↓reduceIte] at hbr
      rcases hbr with ⟨hk2, hni1, hj1, hr2, ho2, hjt, hm⟩
      have hjmp : ∃ tgt0, instrTgt? sl[k]! = some tgt0 ∧ tgt0.toNat = k + 2 := by
        obtain ⟨tgt0, ht0, _, _, hteq⟩ := jmpTgtLocal?_eq_some hjt
        exact ⟨tgt0, ht0, by simpa using hteq.symm⟩
      rcases hjmp with ⟨tgt0, ht0, ht0_eq⟩
      rcases hm with ⟨tgtE, hnext, he1, he2, he3, he4, he5, hinv_m⟩
      cases hic : invertCond? sl[k]! (UInt32.ofNat (o2n.getD tgtE.toNat sl'.size)) with
      | none => rw [hic] at hinv_m; exact False.elim hinv_m
      | some inv =>
        rw [hic] at hinv_m
        refine StepCfgCase.invPair tgt0 tgtE inv tgtE.toNat (o2n.getD tgtE.toNat sl'.size)
          ht0 ht0_eq hk2 hj1 hnext rfl ?_ ?_ hic hinv_m
        · exact ValidLocCfg.chk o2n reach invPair hchk he1 he5 he3 he4 rfl
        · have hninv2 : notInvSecond invPair (k + 2) = true := by
            simp [notInvSecond, hni1]
          exact ValidLocCfg.chk o2n reach invPair hchk hk2 hj1 hr2 hninv2 ho2.symm
    · have hinv_f : invPair.getD k false = false := Bool.eq_false_iff.mpr hinv
      simp only [hinv_f, Bool.false_eq_true, ↓reduceIte] at hbr
      rcases hbr with ⟨tgt, hkk, hk1, htgt_eq, hr1, ho1⟩ | ⟨htgtOk, hfallOk, hrem⟩
      · have hninv1 : notInvSecond invPair (k + 1) = true := by
          simp [notInvSecond, hinv_f]
        exact StepCfgCase.dropped tgt hkk htgt_eq
          (ValidLocCfg.chk o2n reach invPair hchk hk1 hj hr1 hninv1 ho1.symm)
      · have hwf_k : sl[k]!.wf fns
            { fn with entry := 0, codeLen := UInt32.ofNat sl.size } = true := by
          obtain ⟨ins', hget, hw⟩ := wfRange_get 0 sl.size k hsw.2.2 hk
          rw [Nat.zero_add, Array.getElem?_eq_getElem hk] at hget
          cases hget
          simpa [getElem!_pos sl k hk] using hw
        have hrem' : sl'[j]! = match jmpTgtLocal? 0 sl.size sl[k]! with
            | some tOff => jmpSetTgt sl[k]! (UInt32.ofNat (o2n.getD tOff tOff))
            | none => sl[k]! := by
          simpa [remapLocal_eq_of_eq ho2n_sz] using hrem
        refine StepCfgCase.norm ?_ ?_ ?_
        · intro ht
          have hjn : jmpTgtLocal? 0 sl.size sl[k]! = none := by unfold jmpTgtLocal?; simp [ht]
          simpa [hjn] using hrem'
        · intro tgt ht
          have hlt := jmpTgtLocal?_wf hwf_k ht
          simp only [UInt32.toNat_zero, Nat.zero_add, UInt32.toNat_ofNat'] at hlt
          have hmod := Nat.mod_le sl.size (2 ^ 32)
          have ht_lt : tgt.toNat < sl.size := by omega
          have hjt : jmpTgtLocal? 0 sl.size sl[k]! = some tgt.toNat := by
            have h := jmpTgtLocal?_of_instrTgt? ht (Nat.zero_le _) (by simpa using ht_lt)
            simpa using h
          simp only [hjt] at htgtOk hrem'
          rcases htgtOk with ⟨_, hr_t, hni_t, ho_t⟩
          have heq_getD : o2n.getD tgt.toNat tgt.toNat = o2n.getD tgt.toNat sl'.size := by
            rw [array_getD_lt o2n tgt.toNat (by omega),
              array_getD_lt o2n sl'.size (by omega)]
          refine ⟨o2n.getD tgt.toNat sl'.size,
            ValidLocCfg.chk o2n reach invPair hchk ht_lt ho_t hr_t hni_t rfl, ?_⟩
          rw [heq_getD] at hrem'
          exact hrem'
        · intro hnt
          have hnt' : isTerm sl[k]! = false := by rw [isTerm_eq_isTerminator]; exact hnt
          simp only [hnt', Bool.false_eq_true, ↓reduceIte] at hfallOk
          rcases hfallOk with ⟨hk1, hr1, hj1, ho1⟩
          have hninv1 : notInvSecond invPair (k + 1) = true := by
            simp [notInvSecond, hinv_f]
          exact ValidLocCfg.chk o2n reach invPair hchk hk1 hj1 hr1 hninv1 ho1.symm

/-! ## 3. Packed Simulation across Arbitrary `FnCfgRel` Function Slices -/

private inductive SavedCfgRel (P : Prog) (slices slices' : Array (Array Instr))
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[])) :
    AVM.SavedFrame → AVM.SavedFrame → Prop where
  | mk {sf sf' : AVM.SavedFrame} (idx k j : Nat)
      (hidx : idx < P.fns.size)
      (hloc : ValidLocCfg P.fns P.fns[idx] (slices.getD idx #[]) (slices'.getD idx #[]) k j)
      (hpc : sf.pc = prefixSliceSum slices idx + k)
      (hpc' : sf'.pc = prefixSliceSum slices' idx + j)
      (hfr : sf'.frame = sf.frame)
      (hlen : sf.frame.length = P.fns[idx].numSlots.toNat)
      (hrb : sf'.retBase = sf.retBase)
      (hrc : sf'.retCount = sf.retCount)
      (hcrc : sf.retCount = P.fns[idx].retCount.toNat) :
      SavedCfgRel P slices slices' hrel sf sf'

private inductive StackCfgRel (P : Prog) (slices slices' : Array (Array Instr))
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[])) :
    List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil : StackCfgRel P slices slices' hrel [] []
  | cons {sf sf' rest rest'} (hsf : SavedCfgRel P slices slices' hrel sf sf')
      (hrest : StackCfgRel P slices slices' hrel rest rest') :
      StackCfgRel P slices slices' hrel (sf :: rest) (sf' :: rest')

private inductive StateCfgRel (P : Prog) (slices slices' : Array (Array Instr))
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[])) :
    AVM.State → AVM.State → Prop where
  | mk {s s' : AVM.State} (idx k j : Nat)
      (hidx : idx < P.fns.size)
      (hloc : ValidLocCfg P.fns P.fns[idx] (slices.getD idx #[]) (slices'.getD idx #[]) k j)
      (hpc : s.pc = prefixSliceSum slices idx + k)
      (hpc' : s'.pc = prefixSliceSum slices' idx + j)
      (hfr : s'.frame = s.frame)
      (hlen : s.frame.length = P.fns[idx].numSlots.toNat)
      (hrc : s'.retCount = s.retCount)
      (hcrc : s.retCount = P.fns[idx].retCount.toNat)
      (hmem : s'.mem = s.mem)
      (hstk : StackCfgRel P slices slices' hrel s.stk s'.stk) :
      StateCfgRel P slices slices' hrel s s'

private theorem prefixSliceSum_le_total {slices : Array (Array Instr)} {N : Nat}
    (htot : prefixSliceSum slices N < 2 ^ 32) {idx t : Nat} (hidx : idx < N)
    (ht : t < (slices.getD idx #[]).size) :
    prefixSliceSum slices idx + t < 2 ^ 32 := by
  have hm := prefixSliceSum_mono slices (idx + 1) N (by omega)
  simp only [prefixSliceSum] at hm
  omega

private theorem prefixSliceSum_mono_fn {P : Prog} (slices slices' : Array (Array Instr))
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[])) :
    ∀ k ≤ P.fns.size, prefixSliceSum slices' k ≤ prefixSliceSum slices k := by
  intro k hk
  induction k with
  | zero => simp [prefixSliceSum]
  | succ k' ih =>
    have hle := ih (by omega)
    have hsz := fnCfgRel_size_le (hrel k' (by omega))
    simp only [prefixSliceSum]
    omega

private theorem packSlicesZero_code_get' {P : Prog} (slices : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    {idx k : Nat} (hidx : idx < P.fns.size) (hk : k < (slices.getD idx #[]).size) :
    (packSlicesZero P.fnNames P.fns slices P.callTables).code[prefixSliceSum slices idx + k]? =
      some (reloc0 (slices.getD idx #[])[k] (prefixSliceSum slices idx)) := by
  obtain ⟨hfnNames, hfns, _, hper⟩ :=
    packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables
  have he := (hper idx hidx).1
  have hcode := packSlicesZero_code_get slices htot_lt hsw hidx hk
  rw [array_getD_lt _ default (by rw [hfns]; exact hidx), he] at hcode
  exact hcode

private theorem reloc0_eq_none {ins : Instr} (e : Nat) (ht : instrTgt? ins = none) :
    reloc0 ins e = ins := by
  simp [reloc0, ht]

private theorem reloc0_eq_some {ins : Instr} {tgt : UInt32} (e : Nat)
    (ht : instrTgt? ins = some tgt) :
    reloc0 ins e = jmpSetTgt ins (UInt32.ofNat (e + tgt.toNat)) := by
  simp [reloc0, ht]

private theorem reloc0_jmpSetTgt {ins : Instr} {t0 : UInt32} (ht : instrTgt? ins = some t0)
    (e off : Nat) (hoff : off < 2 ^ 32) :
    reloc0 (jmpSetTgt ins (UInt32.ofNat off)) e =
      jmpSetTgt ins (UInt32.ofNat (e + off)) := by
  have ht' := jmpSetTgt_instrTgt? ht (t1 := UInt32.ofNat off)
  rw [reloc0_eq_some e ht', jmpSetTgt_twice, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hoff]

private theorem nat_strong_ind {P : Nat → Prop}
    (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have aux : ∀ k n, n < k → P n := by
    intro k
    induction k with
    | zero => intro _ hn; cases hn
    | succ k' ih => intro n hn; exact h n (fun m hm => ih m (by omega))
  intro n
  exact aux (n + 1) n (Nat.lt_succ_self n)

private theorem cfgStep_callTable_step {P : Prog}
    (slices slices' : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (htot_lt' : prefixSliceSum slices' P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[]))
    {idx k j : Nat} (hidx : idx < P.fns.size)
    {s s' : AVM.State} {tblIdx : UInt32} {idxSlot argBase retBase : Slot}
    {arity retCount : UInt16}
    (hspc : s.pc = prefixSliceSum slices idx + k)
    (hs'pc : s'.pc = prefixSliceSum slices' idx + j)
    (hsfr : s'.frame = s.frame) (hflen : s.frame.length = P.fns[idx].numSlots.toNat)
    (hsrc : s'.retCount = s.retCount) (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hmem : s'.mem = s.mem) (hstk : StackCfgRel P slices slices' hrel s.stk s'.stk)
    (hfall' : ValidLocCfg P.fns P.fns[idx] (slices.getD idx #[]) (slices'.getD idx #[])
      (k + 1) (j + 1))
    (hget_P : (packSlicesFor P slices).code[s.pc]? =
      some (.callTable tblIdx idxSlot argBase retBase arity retCount))
    (hget_P' : (packSlicesFor P slices').code[s'.pc]? =
      some (.callTable tblIdx idxSlot argBase retBase arity retCount)) :
    let Q := packSlicesFor P slices
    let Q' := packSlicesFor P slices'
    AVM.step Q s = .trap ∨
    ∃ s₁ s₁', AVM.step Q s = .next s₁ ∧ AVM.step Q' s' = .next s₁' ∧
      StateCfgRel P slices slices' hrel s₁ s₁' := by
  intro Q Q'
  obtain ⟨_, hfns_q, _, hper_q⟩ := packSlicesFor_props P slices htot_lt
  obtain ⟨_, hfns_q', _, hper_q'⟩ := packSlicesFor_props P slices' htot_lt'
  have hct_q : Q.callTables = P.callTables :=
    packSlicesZero_callTables P.fnNames P.fns slices P.callTables
  have hct_q' : Q'.callTables = P.callTables :=
    packSlicesZero_callTables P.fnNames P.fns slices' P.callTables
  have hsQ : AVM.step Q s =
      AVM.dstep Q (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem s := by
    simp [AVM.step, Q, hget_P]
  have hsQ' : AVM.step Q' s' =
      AVM.dstep Q' (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem s' := by
    simp [AVM.step, Q', hget_P']
  simp only [AVM.dstep, Instr.sem, hct_q, hct_q', hsfr] at hsQ hsQ'
  by_cases hv32 : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32
  · simp only [hv32, ↓reduceIte] at hsQ hsQ'
    cases htbl : P.callTables[tblIdx.toNat]? with
    | none => rw [htbl] at hsQ; exact Or.inl hsQ
    | some tbl =>
      rw [htbl] at hsQ hsQ'; dsimp only at hsQ hsQ'
      cases hfi : tbl[(AVM.frameGet s.frame idxSlot).toNat]? with
      | none => rw [hfi] at hsQ; exact Or.inl hsQ
      | some fnIdx =>
        rw [hfi] at hsQ hsQ'; dsimp only at hsQ hsQ'
        cases hcf_q : Q.fns[fnIdx.toNat]? with
        | none => rw [hcf_q] at hsQ; exact Or.inl hsQ
        | some cfn =>
          have hlt_cq : fnIdx.toNat < Q.fns.size := by
            rcases Nat.lt_or_ge fnIdx.toNat Q.fns.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at hcf_q; cases hcf_q
          have hlt_c : fnIdx.toNat < P.fns.size := hfns_q ▸ hlt_cq
          have hlt_cq' : fnIdx.toNat < Q'.fns.size := hfns_q' ▸ hlt_c
          have hcfn_eq : Q.fns[fnIdx.toNat] = cfn := by
            simpa [Array.getElem?_eq_getElem hlt_cq] using hcf_q
          have hcq := hper_q fnIdx.toNat hlt_c
          have hcq' := hper_q' fnIdx.toNat hlt_c
          have hcf_q' : Q'.fns[fnIdx.toNat]? = some Q'.fns[fnIdx.toNat] :=
            Array.getElem?_eq_getElem hlt_cq'
          rw [hcf_q] at hsQ; dsimp only at hsQ
          rw [hcf_q'] at hsQ'; dsimp only at hsQ'
          rw [show Q'.fns[fnIdx.toNat].arity = cfn.arity by
              dsimp only [Q, Q'] at hcfn_eq ⊢; rw [← hcfn_eq, hcq'.2.2.1, hcq.2.2.1],
            show Q'.fns[fnIdx.toNat].retCount = cfn.retCount by
              dsimp only [Q, Q'] at hcfn_eq ⊢; rw [← hcfn_eq, hcq'.2.2.2.1, hcq.2.2.2.1]]
            at hsQ'
          by_cases hsig : (cfn.arity == arity && cfn.retCount == retCount) = true
          · simp only [hsig, ↓reduceIte] at hsQ hsQ'
            have hcz := validLocCfg_zero (hsw fnIdx.toNat hlt_c) (hrel fnIdx.toNat hlt_c)
            have hstk1 : StackCfgRel P slices slices' hrel
                ({ pc := s.pc + 1, frame := s.frame, retCount := s.retCount,
                   retBase := retBase } :: s.stk)
                ({ pc := s'.pc + 1, frame := s.frame, retCount := s'.retCount,
                   retBase := retBase } :: s'.stk) :=
              StackCfgRel.cons ⟨idx, k + 1, j + 1, hidx, hfall', by dsimp only; omega,
                by dsimp only; omega, rfl, hflen, rfl, hsrc, hrc⟩ hstk
            refine Or.inr ⟨_, _, hsQ, hsQ', fnIdx.toNat, 0, 0, hlt_c, hcz,
              by dsimp only [Q] at hcfn_eq ⊢; simp [← hcfn_eq, hcq.1],
              by dsimp only [Q']; simp [hcq'.1],
              by
                dsimp only [Q, Q'] at hcfn_eq ⊢
                rw [← hcfn_eq, hcq'.2.2.2.2.1, hcq.2.2.2.2.1],
              by
                dsimp only [Q] at hcfn_eq ⊢
                unfold AVM.initFrame
                rw [List.length_append, List.length_take, List.length_replicate,
                  ← hcfn_eq, hcq.2.2.2.2.1]
                omega,
              rfl, by dsimp only [Q] at hcfn_eq ⊢; simp [← hcfn_eq, hcq.2.2.2.1],
              hmem, hstk1⟩
          · simp only [hsig] at hsQ; exact Or.inl hsQ
  · simp only [hv32, ↓reduceIte] at hsQ; exact Or.inl hsQ

private theorem stackCfgRel_pcListRel {P : Prog}
    (slices slices' : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (htot_lt' : prefixSliceSum slices' P.fns.size < 2 ^ 32)
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[])) :
    ∀ {stk stk'}, StackCfgRel P slices slices' hrel stk stk' →
      PcListRel (packSlicesFor P slices) (packSlicesFor P slices')
        (stk.map (·.pc)) (stk'.map (·.pc))
  | _, _, .nil => .nil
  | _, _, .cons ⟨idx, k, j, hidx, hloc, hpc, hpc', _, _, _, _, _⟩ hrest => by
    obtain ⟨_, hfns_q, _, hper_q⟩ :=
      packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables
    obtain ⟨_, hfns_q', _, hper_q'⟩ :=
      packSlicesZero_props P.fnNames P.fns slices' htot_lt' P.callTables
    have ⟨hk, hj⟩ := validLocCfg_lt hloc
    have hq_idx : idx < (packSlicesFor P slices).fns.size := hfns_q ▸ hidx
    have hq'_idx : idx < (packSlicesFor P slices').fns.size := hfns_q' ▸ hidx
    obtain ⟨he, hcl, _, _, _, _⟩ := hper_q idx hidx
    obtain ⟨he', hcl', _, _, _, _⟩ := hper_q' idx hidx
    have he1 : (packSlicesFor P slices).fns[idx].entry.toNat = prefixSliceSum slices idx := he
    have hcl1 : (packSlicesFor P slices).fns[idx].codeLen.toNat =
        (slices.getD idx #[]).size := hcl
    have he2 : (packSlicesFor P slices').fns[idx].entry.toNat = prefixSliceSum slices' idx := he'
    have hcl2 : (packSlicesFor P slices').fns[idx].codeLen.toNat =
        (slices'.getD idx #[]).size := hcl'
    exact .cons ⟨idx, hq_idx, hq'_idx,
        by dsimp only; rw [hpc]; omega, by dsimp only; rw [hpc]; omega,
        by dsimp only; rw [hpc']; omega, by dsimp only; rw [hpc']; omega⟩
      (stackCfgRel_pcListRel slices slices' htot_lt htot_lt' hrel hrest)

private theorem packSlicesZero_cfgStep_aux {P : Prog} (hwf : P.wf = true)
    (slices slices' : Array (Array Instr))
    (_hsz : slices.size = P.fns.size) (_hsz' : slices'.size = P.fns.size)
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[]))
    {rs : List UInt64} {m' : Mem 64} :
    ∀ (n : Nat) (s s' : AVM.State),
      StateCfgRel P slices slices' hrel s s' →
      AVM.run (packSlicesFor P slices) n s = .done rs m' →
      ∃ n', AVM.run (packSlicesFor P slices') n' s' = .done rs m' := by
  intro n
  induction n using nat_strong_ind with
  | h n ih =>
    intro s s' hsrel hrun
    let Q := packSlicesFor P slices
    let Q' := packSlicesFor P slices'
    have htot_lt' : prefixSliceSum slices' P.fns.size < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (prefixSliceSum_mono_fn slices slices' hrel P.fns.size (Nat.le_refl _))
        htot_lt
    have hsw' : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices'.getD i #[]) :=
      fun i hi => fnCfgRel_slice0Wf (hsw i hi) (hrel i hi)
    obtain ⟨hfn_q, hfns_q, _, hper_q⟩ := packSlicesFor_props P slices htot_lt
    obtain ⟨hfn_q', hfns_q', _, hper_q'⟩ := packSlicesFor_props P slices' htot_lt'
    have hqwc := packSlicesZero_wf_closed hwf slices htot_lt hsw
    have hfns_eq : Q'.fns.size = Q.fns.size := by rw [hfns_q', hfns_q]
    rcases hsrel with ⟨idx, k, j, hidx, hloc, hspc, hs'pc, hsfr, hflen, hsrc, hrc, hmem, hstk⟩
    have hlt_pair := validLocCfg_lt hloc
    have hk : k < (slices.getD idx #[]).size := hlt_pair.1
    have hj : j < (slices'.getD idx #[]).size := hlt_pair.2
    have hget_P : Q.code[s.pc]? =
        some (reloc0 (slices.getD idx #[])[k] (prefixSliceSum slices idx)) := by
      rw [hspc]; exact packSlicesZero_code_get' slices htot_lt hsw hidx hk
    have hget_P' : Q'.code[s'.pc]? =
        some (reloc0 (slices'.getD idx #[])[j] (prefixSliceSum slices' idx)) := by
      rw [hs'pc]; exact packSlicesZero_code_get' slices' htot_lt' hsw' hidx hj
    have he_q : (Q.fns[idx]'(hfns_q ▸ hidx)).entry.toNat = prefixSliceSum slices idx :=
      (hper_q idx hidx).1
    have he_q' : (Q'.fns[idx]'(hfns_q' ▸ hidx)).entry.toNat = prefixSliceSum slices' idx :=
      (hper_q' idx hidx).1
    rcases locCfg_analyze (hsw idx hidx) hloc with
      ⟨tgt0, tgtE, inv, eOff, eNew, ht0, ht0_eq, hk2, hj1, hsl_k1, heOff, he_loc, hf_loc,
        hinv, hinv_eq⟩
    | ⟨tgt, hins, htgt, hnext⟩
    | ⟨htgt_none, htgt_some, hfall⟩
    · -- Case 1: inverted conditional pair `cond (k+2); .jmp E` ↦ `inv E'`
      have hsll_k : (slices.getD idx #[])[k] = (slices.getD idx #[])[k]! :=
        (getElem!_pos (slices.getD idx #[]) k hk).symm
      have hsll_j : (slices'.getD idx #[])[j] = (slices'.getD idx #[])[j]! :=
        (getElem!_pos (slices'.getD idx #[]) j hj).symm
      rw [hsll_k] at hget_P
      rw [hsll_j, hinv_eq] at hget_P'
      have heNew_lt : eNew < (slices'.getD idx #[]).size := (validLocCfg_lt he_loc).2
      have heNew_32 : eNew < 2 ^ 32 := by
        have := prefixSliceSum_le_total htot_lt' hidx heNew_lt
        omega
      obtain ⟨hinv', hinv_tgt⟩ := invertCond?_jmpSetTgt
        (t1 := UInt32.ofNat (prefixSliceSum slices' idx + eNew)) hinv
      have h_reloc_inv : reloc0 inv (prefixSliceSum slices' idx) =
          jmpSetTgt inv (UInt32.ofNat (prefixSliceSum slices' idx + eNew)) := by
        rw [reloc0_eq_some _ hinv_tgt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt heNew_32]
      have h_reloc_k : reloc0 (slices.getD idx #[])[k]! (prefixSliceSum slices idx) =
          jmpSetTgt (slices.getD idx #[])[k]!
            (UInt32.ofNat (prefixSliceSum slices idx + (k + 2))) := by
        rw [reloc0_eq_some _ ht0, ht0_eq]
      have hsQ : AVM.step Q s = AVM.dstep Q
          (jmpSetTgt (slices.getD idx #[])[k]!
            (UInt32.ofNat (prefixSliceSum slices idx + (k + 2)))).sem s := by
        rw [AVM.step, hget_P, h_reloc_k]
      have hsQ' : AVM.step Q' s' = AVM.dstep Q'
          (jmpSetTgt inv (UInt32.ofNat (prefixSliceSum slices' idx + eNew))).sem s' := by
        rw [AVM.step, hget_P', h_reloc_inv]
      have h_inv_step2 := dstep_invertCond Q Q' hinv' ht0 s s' hsfr
        (t₂ := UInt32.ofNat (prefixSliceSum slices idx + (k + 2)))
      have hk2_32 : prefixSliceSum slices idx + (k + 2) < 2 ^ 32 :=
        prefixSliceSum_le_total htot_lt hidx hk2
      have heNew_full_32 : prefixSliceSum slices' idx + eNew < 2 ^ 32 :=
        prefixSliceSum_le_total htot_lt' hidx heNew_lt
      rcases h_inv_step2 with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · obtain ⟨n1, rfl, hlt_n, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
        have hpc1 : (UInt32.ofNat (prefixSliceSum slices idx + (k + 2))).toNat =
            prefixSliceSum slices idx + (k + 2) := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk2_32]
        have hrel1 : StateCfgRel P slices slices' hrel
            { s with pc := (UInt32.ofNat (prefixSliceSum slices idx + (k + 2))).toNat }
            { s' with pc := s'.pc + 1 } :=
          ⟨idx, k + 2, j + 1, hidx, hf_loc, by dsimp only; exact hpc1, by dsimp only; omega, hsfr,
            by simpa using hflen, hsrc, hrc, hmem, hstk⟩
        obtain ⟨n', hn'⟩ := ih n1 (by omega) _ _ hrel1 hrun1
        exact ⟨n' + 1, by rw [AVM.run, hsQ', hd2]; exact hn'⟩
      · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
        have heOff_lt : eOff < (slices.getD idx #[]).size := (validLocCfg_lt he_loc).1
        have hk1_lt : k + 1 < (slices.getD idx #[]).size := by omega
        have hcode_k1 : Q.code[s.pc + 1]? =
            some (.jmp (UInt32.ofNat (prefixSliceSum slices idx + eOff))) := by
          have h := packSlicesZero_code_get' slices htot_lt hsw hidx hk1_lt
          rw [getElem!_pos (slices.getD idx #[]) (k + 1) hk1_lt] at hsl_k1
          rw [hsl_k1] at h
          simp only [reloc0, instrTgt?, jmpSetTgt, heOff] at h
          rwa [show s.pc + 1 = prefixSliceSum slices idx + (k + 1) by omega]
        have heOff_32 : prefixSliceSum slices idx + eOff < 2 ^ 32 :=
          prefixSliceSum_le_total htot_lt hidx heOff_lt
        have hstep2 : AVM.step Q { s with pc := s.pc + 1 } =
            .next { s with pc := prefixSliceSum slices idx + eOff } := by
          rw [AVM.step, hcode_k1]
          dsimp only [AVM.dstep, Instr.sem]
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt heOff_32]
        obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hstep2 n1 rs m' hrun1
        have hrel2 : StateCfgRel P slices slices' hrel
            { s with pc := prefixSliceSum slices idx + eOff }
            { s' with pc := (UInt32.ofNat (prefixSliceSum slices' idx + eNew)).toNat } :=
          ⟨idx, eOff, eNew, hidx, he_loc, rfl,
            by dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt heNew_full_32],
            hsfr, by simpa using hflen, hsrc, hrc, hmem, hstk⟩
        obtain ⟨n', hn'⟩ := ih n2 (by omega) _ _ hrel2 hrun2
        exact ⟨n' + 1, by rw [AVM.run, hsQ', hd2]; exact hn'⟩
    · -- Case 2: dropped `.jmp (k+1)` (`Q` steps `k ↦ k+1`, `Q'` stutters at `j`)
      rw [getElem!_pos (slices.getD idx #[]) k hk] at hins
      rw [hins] at hget_P
      simp only [reloc0, instrTgt?, jmpSetTgt, htgt] at hget_P
      have hk1_lt : k + 1 < (slices.getD idx #[]).size := (validLocCfg_lt hnext).1
      have hk1_32 : prefixSliceSum slices idx + (k + 1) < 2 ^ 32 :=
        prefixSliceSum_le_total htot_lt hidx hk1_lt
      have hstepQ : AVM.step Q s =
          .next { s with pc := prefixSliceSum slices idx + (k + 1) } := by
        rw [AVM.step, hget_P]
        dsimp only [AVM.dstep, Instr.sem]
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk1_32]
      obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hstepQ n rs m' hrun
      have hrel1 : StateCfgRel P slices slices' hrel
          { s with pc := prefixSliceSum slices idx + (k + 1) } s' :=
        ⟨idx, k + 1, j, hidx, hnext, rfl, hs'pc, hsfr, by simpa using hflen,
          hsrc, hrc, hmem, hstk⟩
      exact ih n1 (by omega) _ _ hrel1 hrun1
    · -- Case 3: normal instruction (`trap`, `ret`, `call`, nonCtrl, `jmp`/`br`)
      have hsll_k : (slices.getD idx #[])[k] = (slices.getD idx #[])[k]! :=
        (getElem!_pos (slices.getD idx #[]) k hk).symm
      have hsll_j : (slices'.getD idx #[])[j] = (slices'.getD idx #[])[j]! :=
        (getElem!_pos (slices'.getD idx #[]) j hj).symm
      rw [hsll_k] at hget_P
      rw [hsll_j] at hget_P'
      generalize hins_def : (slices.getD idx #[])[k]! = ins at hget_P htgt_none htgt_some hfall
      by_cases h_trap : ins = .trap
      · subst h_trap
        rw [reloc0_eq_none _ rfl] at hget_P
        rw [htgt_none rfl, reloc0_eq_none _ rfl] at hget_P'
        have htrap : AVM.step Q s = .trap := by
          simp [Q, AVM.step, hget_P, AVM.dstep, Instr.sem]
        exact absurd hrun (run_step_trap htrap n rs m')
      by_cases h_ret : ∃ resBase, ins = .ret resBase
      · rcases h_ret with ⟨resBase, rfl⟩
        rw [reloc0_eq_none _ rfl] at hget_P
        rw [htgt_none rfl, reloc0_eq_none _ rfl] at hget_P'
        cases hstk_s : s.stk with
        | nil =>
          cases hstk_s' : s'.stk with
          | nil =>
            have hsQ : AVM.step Q s = AVM.dstep Q (Instr.ret resBase).sem s := by
              simp [Q, AVM.step, hget_P]
            have hsQ' : AVM.step Q' s' = AVM.dstep Q' (Instr.ret resBase).sem s' := by
              simp [Q', AVM.step, hget_P']
            simp only [AVM.dstep, Instr.sem, hsfr, hsrc, hstk_s, hstk_s'] at hsQ hsQ'
            cases n with
            | zero => simp [AVM.run] at hrun
            | succ m =>
              simp only [Q, AVM.run, hsQ] at hrun
              injection hrun with hrs hmem_eq
              refine ⟨1, ?_⟩
              rw [show (1 : Nat) = 0 + 1 from rfl, AVM.run, hsQ', hrs, hmem, hmem_eq]
          | cons sf' stk' =>
            rw [hstk_s, hstk_s'] at hstk
            exact absurd hstk (fun h => by cases h)
        | cons sf stk =>
          cases hstk_s' : s'.stk with
          | nil =>
            rw [hstk_s, hstk_s'] at hstk
            exact absurd hstk (fun h => by cases h)
          | cons sf' stk' =>
            rw [hstk_s, hstk_s'] at hstk
            cases hstk with
            | cons hsf_rel hrest_rel =>
              rcases hsf_rel with
                ⟨cIdx, rk, rj, hcidx, hcloc, hsf_pc, hsf'_pc,
                 hsf_fr, hsf_len, hsf_rb, hsf_rc, hsf_crc⟩
              have hsQ : AVM.step Q s =
                  .next { pc := sf.pc,
                          frame := AVM.writeSlice sf.frame sf.retBase.toNat
                            (AVM.readSlice s.frame resBase.toNat s.retCount),
                          retCount := sf.retCount, mem := s.mem, stk := stk } := by
                simp only [AVM.step, hget_P, AVM.dstep, Instr.sem, hstk_s]
              have hsQ' : AVM.step Q' s' =
                  .next { pc := sf'.pc,
                          frame := AVM.writeSlice sf'.frame sf'.retBase.toNat
                            (AVM.readSlice s'.frame resBase.toNat s'.retCount),
                          retCount := sf'.retCount, mem := s'.mem, stk := stk' } := by
                simp only [AVM.step, hget_P', AVM.dstep, Instr.sem, hstk_s']
              obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsQ n rs m' hrun
              have hfr1 : AVM.writeSlice sf'.frame sf'.retBase.toNat
                    (AVM.readSlice s'.frame resBase.toNat s'.retCount) =
                  AVM.writeSlice sf.frame sf.retBase.toNat
                    (AVM.readSlice s.frame resBase.toNat s.retCount) := by
                simp only [hsf_fr, hsf_rb, hsfr, hsrc]
              have hlen1 : (AVM.writeSlice sf.frame sf.retBase.toNat
                  (AVM.readSlice s.frame resBase.toNat s.retCount)).length =
                  P.fns[cIdx].numSlots.toNat := by
                simp [writeSlice_length, hsf_len]
              have hrel1 : StateCfgRel P slices slices' hrel
                  { pc := sf.pc,
                    frame := AVM.writeSlice sf.frame sf.retBase.toNat
                      (AVM.readSlice s.frame resBase.toNat s.retCount),
                    retCount := sf.retCount, mem := s.mem, stk := stk }
                  { pc := sf'.pc,
                    frame := AVM.writeSlice sf'.frame sf'.retBase.toNat
                      (AVM.readSlice s'.frame resBase.toNat s'.retCount),
                    retCount := sf'.retCount, mem := s'.mem, stk := stk' } :=
                ⟨cIdx, rk, rj, hcidx, hcloc, hsf_pc, hsf'_pc, hfr1, hlen1,
                  hsf_rc, hsf_crc, hmem, hrest_rel⟩
              obtain ⟨n', hn'⟩ := ih n1 (by omega) _ _ hrel1 hrun1
              exact ⟨n' + 1, by rw [AVM.run, hsQ']; exact hn'⟩
      by_cases h_call : ∃ fnIdx argBase retBase, ins = .call fnIdx argBase retBase
      · rcases h_call with ⟨fnIdx, argBase, retBase, rfl⟩
        rw [reloc0_eq_none _ rfl] at hget_P
        rw [htgt_none rfl, reloc0_eq_none _ rfl] at hget_P'
        have hsQ : AVM.step Q s = AVM.dstep Q (Instr.call fnIdx argBase retBase).sem s := by
          simp [AVM.step, hget_P]
        have hsQ' : AVM.step Q' s' = AVM.dstep Q' (Instr.call fnIdx argBase retBase).sem s' := by
          simp [AVM.step, hget_P']
        have hlt_c : fnIdx.toNat < P.fns.size := by
          obtain ⟨ins', hget_c, hw_k⟩ :=
            wfRange_get 0 (slices.getD idx #[]).size k (hsw idx hidx).2.2 hk
          rw [Nat.zero_add, Array.getElem?_eq_getElem hk, ← getElem!_pos (slices.getD idx #[]) k hk,
            hins_def] at hget_c
          cases hget_c
          simp only [Instr.wf] at hw_k
          rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hw_k; cases hw_k
        have hlt_cq : fnIdx.toNat < Q.fns.size := hfns_q ▸ hlt_c
        have hlt_cq' : fnIdx.toNat < Q'.fns.size := hfns_q' ▸ hlt_c
        have hcf_q : Q.fns[fnIdx.toNat]? = some Q.fns[fnIdx.toNat] :=
          Array.getElem?_eq_getElem hlt_cq
        have hcf_q' : Q'.fns[fnIdx.toNat]? = some Q'.fns[fnIdx.toNat] :=
          Array.getElem?_eq_getElem hlt_cq'
        simp only [AVM.dstep, Instr.sem, hcf_q] at hsQ
        simp only [AVM.dstep, Instr.sem, hcf_q'] at hsQ'
        obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsQ n rs m' hrun
        have hfall' := hfall rfl
        have hcq := hper_q fnIdx.toNat hlt_c
        have hcq' := hper_q' fnIdx.toNat hlt_c
        have hcz := validLocCfg_zero (hsw fnIdx.toNat hlt_c) (hrel fnIdx.toNat hlt_c)
        have hfr1 : AVM.initFrame Q'.fns[fnIdx.toNat].numSlots.toNat
            (AVM.readSlice s'.frame argBase.toNat Q'.fns[fnIdx.toNat].arity.toNat) =
            AVM.initFrame Q.fns[fnIdx.toNat].numSlots.toNat
              (AVM.readSlice s.frame argBase.toNat Q.fns[fnIdx.toNat].arity.toNat) := by
          simp only [Q, Q', hcq.2.2.1, hcq'.2.2.1, hcq.2.2.2.2.1, hcq'.2.2.2.2.1, hsfr]
        have hstk1 : StackCfgRel P slices slices' hrel
            ({ pc := s.pc + 1, frame := s.frame, retCount := s.retCount,
               retBase := retBase } :: s.stk)
            ({ pc := s'.pc + 1, frame := s'.frame, retCount := s'.retCount,
               retBase := retBase } :: s'.stk) :=
          StackCfgRel.cons
            ⟨idx, k + 1, j + 1, hidx, hfall', by dsimp only; omega, by dsimp only; omega,
              hsfr, hflen, rfl, hsrc, hrc⟩ hstk
        have hrel1 : StateCfgRel P slices slices' hrel
            { pc := Q.fns[fnIdx.toNat].entry.toNat,
              frame := AVM.initFrame Q.fns[fnIdx.toNat].numSlots.toNat
                (AVM.readSlice s.frame argBase.toNat Q.fns[fnIdx.toNat].arity.toNat),
              retCount := Q.fns[fnIdx.toNat].retCount.toNat, mem := s.mem,
              stk := { pc := s.pc + 1, frame := s.frame, retCount := s.retCount,
                       retBase := retBase } :: s.stk }
            { pc := Q'.fns[fnIdx.toNat].entry.toNat,
              frame := AVM.initFrame Q'.fns[fnIdx.toNat].numSlots.toNat
                (AVM.readSlice s'.frame argBase.toNat Q'.fns[fnIdx.toNat].arity.toNat),
              retCount := Q'.fns[fnIdx.toNat].retCount.toNat, mem := s'.mem,
              stk := { pc := s'.pc + 1, frame := s'.frame, retCount := s'.retCount,
                       retBase := retBase } :: s'.stk } :=
          ⟨fnIdx.toNat, 0, 0, hlt_c, hcz,
            by dsimp only [Q]; simp [hcq.1],
            by dsimp only [Q']; simp [hcq'.1],
            hfr1,
            by
              dsimp only [Q]
              unfold AVM.initFrame
              rw [List.length_append, List.length_take, List.length_replicate, hcq.2.2.2.2.1]
              omega,
            by dsimp only [Q, Q']; simp [hcq.2.2.2.1, hcq'.2.2.2.1],
            by dsimp only [Q]; simp [hcq.2.2.2.1],
            hmem, hstk1⟩
        obtain ⟨n', hn'⟩ := ih n1 (by omega) _ _ hrel1 hrun1
        exact ⟨n' + 1, by rw [AVM.run, hsQ']; exact hn'⟩
      by_cases h_callTbl : ∃ tblIdx idxSlot argBase retBase arity retCount,
          ins = .callTable tblIdx idxSlot argBase retBase arity retCount
      · rcases h_callTbl with ⟨tblIdx, idxSlot, argBase, retBase, arity, retCount, rfl⟩
        rw [reloc0_eq_none _ rfl] at hget_P
        rw [htgt_none rfl, reloc0_eq_none _ rfl] at hget_P'
        rcases cfgStep_callTable_step slices slices' htot_lt htot_lt' hsw hrel hidx
            hspc hs'pc hsfr hflen hsrc hrc hmem hstk (hfall rfl) hget_P hget_P' with
          htrap | ⟨s₁, s₁', hsQ, hsQ', hrel1⟩
        · exact absurd hrun (run_step_trap htrap n rs m')
        · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsQ n rs m' hrun
          obtain ⟨n', hn'⟩ := ih n1 (by omega) _ _ hrel1 hrun1
          exact ⟨n' + 1, by rw [AVM.run, hsQ']; exact hn'⟩
      have hnoCall : ∀ fn a r, ins ≠ .call fn a r := fun fn a r h => h_call ⟨fn, a, r, h⟩
      have hnoCallTbl : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc :=
        fun t i a r ar rc h => h_callTbl ⟨t, i, a, r, ar, rc, h⟩
      have hnoRet : ∀ r, ins ≠ .ret r := fun r h => h_ret ⟨r, h⟩
      cases ht : instrTgt? ins with
      | none =>
        rw [reloc0_eq_none _ ht] at hget_P
        rw [htgt_none ht, reloc0_eq_none _ ht] at hget_P'
        have hsQ : AVM.step Q s = AVM.dstep Q ins.sem s := by simp [AVM.step, hget_P]
        have hsQ' : AVM.step Q' s' = AVM.dstep Q' ins.sem s' := by simp [AVM.step, hget_P']
        have hsm_qq' : SameStackMeta Q Q' :=
          sameStackMeta_of_both_contig hfns_eq
            (packSlicesFor_checkFnContig slices htot_lt hsw)
            (packSlicesFor_checkFnContig slices' htot_lt' hsw') rfl rfl
        have hcl_q : (Q.fns[idx]'(hfns_q ▸ hidx)).codeLen.toNat =
            (slices.getD idx #[]).size := (hper_q idx hidx).2.1
        have hcl_q' : (Q'.fns[idx]'(hfns_q' ▸ hidx)).codeLen.toNat =
            (slices'.getD idx #[]).size := (hper_q' idx hidx).2.1
        have hsp_qq' := hsm_qq'.evalSp_eq (pc := s.pc) (pc' := s'.pc)
          ⟨idx, hfns_q ▸ hidx, hfns_q' ▸ hidx,
            by rw [hspc, ← he_q]; exact Nat.le_add_right _ _,
            by rw [hspc, ← he_q, hcl_q]; exact Nat.add_lt_add_left hk _,
            by rw [hs'pc, ← he_q']; exact Nat.le_add_right _ _,
            by rw [hs'pc, ← he_q', hcl_q']; exact Nat.add_lt_add_left hj _⟩
          (stackCfgRel_pcListRel slices slices' htot_lt htot_lt' hrel hstk)
        rcases dstep_nonCtrl Q Q' ins ht hnoCall hnoCallTbl hnoRet h_trap s s' hsfr hmem
            hsp_qq' with
          ⟨ht1, _⟩ | ⟨f1, m1, hd1, hd2⟩
        · exact absurd hrun (run_step_trap (by rw [hsQ, ht1]) n rs m')
        · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
          have hnt := isTerminator_false_of_nonCtrl ht hnoRet h_trap
          have hfall' := hfall hnt
          have hfl1 : f1.length = P.fns[idx].numSlots.toNat := by
            have := dstep_instr_frame_length hnoCall hnoCallTbl hnoRet hd1
            simpa [hflen] using this
          have hrel1 : StateCfgRel P slices slices' hrel
              { s with pc := s.pc + 1, frame := f1, mem := m1 }
              { s' with pc := s'.pc + 1, frame := f1, mem := m1 } :=
            ⟨idx, k + 1, j + 1, hidx, hfall', by dsimp only; omega, by dsimp only; omega,
              rfl, hfl1, hsrc, hrc, rfl, hstk⟩
          obtain ⟨n', hn'⟩ := ih n1 (by omega) _ _ hrel1 hrun1
          exact ⟨n' + 1, by simp only [AVM.run]; rw [hsQ', hd2]; exact hn'⟩
      | some tgt =>
        obtain ⟨tNew, ht_loc, hs'_eq⟩ := htgt_some tgt ht
        have ht_lt : tgt.toNat < (slices.getD idx #[]).size := (validLocCfg_lt ht_loc).1
        have htNew_lt : tNew < (slices'.getD idx #[]).size := (validLocCfg_lt ht_loc).2
        have ht_32 : prefixSliceSum slices idx + tgt.toNat < 2 ^ 32 :=
          prefixSliceSum_le_total htot_lt hidx ht_lt
        have htNew_32 : tNew < 2 ^ 32 := by
          have := prefixSliceSum_le_total htot_lt' hidx htNew_lt; omega
        have htNew_full_32 : prefixSliceSum slices' idx + tNew < 2 ^ 32 :=
          prefixSliceSum_le_total htot_lt' hidx htNew_lt
        rw [hs'_eq, reloc0_jmpSetTgt ht _ _ htNew_32] at hget_P'
        rw [reloc0_eq_some _ ht] at hget_P
        let t1 := UInt32.ofNat (prefixSliceSum slices idx + tgt.toNat)
        let t2 := UInt32.ofNat (prefixSliceSum slices' idx + tNew)
        have ht_jmp1 : instrTgt? (jmpSetTgt ins t1) = some t1 := jmpSetTgt_instrTgt? ht
        have hsQ : AVM.step Q s = AVM.dstep Q (jmpSetTgt ins t1).sem s := by
          rw [AVM.step, hget_P]
        have hsQ' : AVM.step Q' s' = AVM.dstep Q' (jmpSetTgt ins t2).sem s' := by
          rw [AVM.step, hget_P']
        rcases dstep_jmpSetTgt Q Q' (jmpSetTgt ins t1) t2 ht_jmp1 s s' hsfr hmem with
          ⟨htrap1, _⟩ | ⟨f1, ⟨hd1, hd2⟩ | ⟨hnt, hd1, hd2⟩⟩
        · exact absurd hrun (run_step_trap (by rw [hsQ, htrap1]) n rs m')
        · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
          have hfl1 : f1.length = P.fns[idx].numSlots.toNat := by
            have hnc1 : ∀ fn a r, jmpSetTgt ins t1 ≠ .call fn a r := by
              intro fn a r heq; cases ins <;> simp only [instrTgt?] at ht <;>
                cases ht <;> cases heq
            have hnct1 : ∀ t i a r ar rc, jmpSetTgt ins t1 ≠ .callTable t i a r ar rc := by
              intro t i a r ar rc heq; cases ins <;> simp only [instrTgt?] at ht <;>
                cases ht <;> cases heq
            have hnr1 : ∀ r, jmpSetTgt ins t1 ≠ .ret r := by
              intro r heq; cases ins <;> simp only [instrTgt?] at ht <;>
                cases ht <;> cases heq
            have := dstep_instr_frame_length hnc1 hnct1 hnr1 hd1; simpa [hflen] using this
          have ht1_nat : t1.toNat = prefixSliceSum slices idx + tgt.toNat := by
            dsimp only [t1]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt ht_32]
          have ht2_nat : t2.toNat = prefixSliceSum slices' idx + tNew := by
            dsimp only [t2]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt htNew_full_32]
          have hrel1 : StateCfgRel P slices slices' hrel
              { s with pc := t1.toNat, frame := f1 }
              { s' with pc := t2.toNat, frame := f1 } :=
            ⟨idx, tgt.toNat, tNew, hidx, ht_loc, ht1_nat, ht2_nat, rfl, hfl1,
              hsrc, hrc, hmem, hstk⟩
          obtain ⟨n', hn'⟩ := ih n1 (by omega) _ _ hrel1 hrun1
          rw [jmpSetTgt_twice] at hd2
          exact ⟨n' + 1, by rw [AVM.run, hsQ', hd2]; exact hn'⟩
        · obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next (by rw [hsQ, hd1]) n rs m' hrun
          have hnt_ins : ins.isTerminator = false := by
            have hnt1 : (jmpSetTgt ins t1).isTerminator = false := by
              rw [← isTerm_eq_isTerminator]; exact hnt
            have hterm_eq : isTerm (jmpSetTgt ins t1) = isTerm ins := jmpSetTgt_isTerm ins t1
            rw [← isTerm_eq_isTerminator, ← hterm_eq, isTerm_eq_isTerminator]
            exact hnt1
          have hfall' := hfall hnt_ins
          have hfl1 : f1.length = P.fns[idx].numSlots.toNat := by
            have hnc1 : ∀ fn a r, jmpSetTgt ins t1 ≠ .call fn a r := by
              intro fn a r heq; cases ins <;> simp only [instrTgt?] at ht <;>
                cases ht <;> cases heq
            have hnct1 : ∀ t i a r ar rc, jmpSetTgt ins t1 ≠ .callTable t i a r ar rc := by
              intro t i a r ar rc heq; cases ins <;> simp only [instrTgt?] at ht <;>
                cases ht <;> cases heq
            have hnr1 : ∀ r, jmpSetTgt ins t1 ≠ .ret r := by
              intro r heq; cases ins <;> simp only [instrTgt?] at ht <;>
                cases ht <;> cases heq
            have := dstep_instr_frame_length hnc1 hnct1 hnr1 hd1; simpa [hflen] using this
          have hrel1 : StateCfgRel P slices slices' hrel
              { s with pc := s.pc + 1, frame := f1 }
              { s' with pc := s'.pc + 1, frame := f1 } :=
            ⟨idx, k + 1, j + 1, hidx, hfall', by dsimp only; omega, by dsimp only; omega,
              rfl, hfl1, hsrc, hrc, hmem, hstk⟩
          obtain ⟨n', hn'⟩ := ih n1 (by omega) _ _ hrel1 hrun1
          rw [jmpSetTgt_twice] at hd2
          exact ⟨n' + 1, by rw [AVM.run, hsQ', hd2]; exact hn'⟩

public theorem packSlicesZero_cfgStep_sound {P : Prog} (hwf : P.wf = true)
    (slices slices' : Array (Array Instr))
    (hsz : slices.size = P.fns.size) (hsz' : slices'.size = P.fns.size)
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    (hrel : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (slices.getD i #[]) (slices'.getD i #[]))
    {fn : String} {args : List UInt64} {m m' : Mem 64} {n : Nat} {rs : List UInt64}
    (hrun : AVM.run (packSlicesFor P slices) n
      (AVM.init (packSlicesFor P slices) fn args m) = .done rs m') :
    ∃ n', AVM.run (packSlicesFor P slices') n'
      (AVM.init (packSlicesFor P slices') fn args m) = .done rs m' := by
  let Q := packSlicesFor P slices
  let Q' := packSlicesFor P slices'
  have htot_lt' : prefixSliceSum slices' P.fns.size < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (prefixSliceSum_mono_fn slices slices' hrel P.fns.size (Nat.le_refl _))
      htot_lt
  obtain ⟨hfn_q, hfns_q, _, hper_q⟩ := packSlicesFor_props P slices htot_lt
  obtain ⟨hfn_q', hfns_q', _, hper_q'⟩ := packSlicesFor_props P slices' htot_lt'
  change AVM.run Q n (AVM.init Q fn args m) = .done rs m' at hrun
  change ∃ n', AVM.run Q' n' (AVM.init Q' fn args m) = .done rs m'
  unfold AVM.init at hrun ⊢
  cases hf : Q.findFn fn with
  | none =>
    simp only [hf] at hrun
    have htrap :
        AVM.step Q { pc := Q.code.size, frame := [], retCount := 0, mem := m, stk := [] } =
          .trap := by simp [AVM.step]
    exact absurd hrun (run_step_trap htrap n rs m')
  | some idx =>
    have hf' : Q'.findFn fn = some idx := by
      unfold Prog.findFn; rw [hfn_q', ← hfn_q]; exact hf
    simp only [hf] at hrun
    simp only [hf']
    cases hget_q : Q.fns[idx]? with
    | none =>
      simp only [hget_q] at hrun
      have htrap :
          AVM.step Q { pc := Q.code.size, frame := [], retCount := 0, mem := m, stk := [] } =
            .trap := by simp [AVM.step]
      exact absurd hrun (run_step_trap htrap n rs m')
    | some fnq =>
      have hidx_q : idx < Q.fns.size := by
        rcases Nat.lt_or_ge idx Q.fns.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hget_q; cases hget_q
      have hidx : idx < P.fns.size := hfns_q ▸ hidx_q
      have hidx_q' : idx < Q'.fns.size := hfns_q' ▸ hidx
      have hget_q' : Q'.fns[idx]? = some Q'.fns[idx] := Array.getElem?_eq_getElem hidx_q'
      have hfn_eq : fnq = Q.fns[idx] := by
        rw [Array.getElem?_eq_getElem hidx_q] at hget_q; exact (Option.some.inj hget_q).symm
      rw [hget_q] at hrun
      rw [hget_q']
      dsimp only at hrun ⊢
      have hq_i := hper_q idx hidx
      have hq'_i := hper_q' idx hidx
      have hcz := validLocCfg_zero (hsw idx hidx) (hrel idx hidx)
      have hrel0 : StateCfgRel P slices slices' hrel
          ⟨fnq.entry.toNat, AVM.initFrame fnq.numSlots.toNat args,
            fnq.retCount.toNat, m, []⟩
          ⟨Q'.fns[idx].entry.toNat, AVM.initFrame Q'.fns[idx].numSlots.toNat args,
            Q'.fns[idx].retCount.toNat, m, []⟩ :=
        ⟨idx, 0, 0, hidx, hcz,
          by dsimp only; simp [Q, hfn_eq, hq_i.1],
          by dsimp only; simp [Q', hq'_i.1],
          by dsimp only; simp [Q, Q', hfn_eq, hq_i.2.2.2.2.1, hq'_i.2.2.2.2.1],
          by
            dsimp only
            unfold AVM.initFrame
            rw [List.length_append, List.length_take, List.length_replicate, hfn_eq]
            dsimp only [Q]
            rw [hq_i.2.2.2.2.1]
            omega,
          by dsimp only; simp [Q, Q', hfn_eq, hq_i.2.2.2.1, hq'_i.2.2.2.1],
          by dsimp only; simp [Q, hfn_eq, hq_i.2.2.2.1],
          rfl, StackCfgRel.nil⟩
      exact packSlicesZero_cfgStep_aux hwf slices slices' hsz hsz' htot_lt hsw hrel n _ _ hrel0
        hrun

/-! ## 4. Full Composition: `cleanProgJmps_fn_spec` & `cleanProgJmps_sound` -/

private theorem packSlicesZero_congr {P : Prog} (s1 s2 : Array (Array Instr))
    (hsz1 : s1.size = P.fns.size) (hsz2 : s2.size = P.fns.size)
    (heq : ∀ i, i < P.fns.size → s1.getD i #[] = s2.getD i #[]) :
    packSlicesZero P.fnNames P.fns s1 P.callTables =
      packSlicesZero P.fnNames P.fns s2 P.callTables := by
  have h : s1 = s2 := by
    apply Array.ext (by omega)
    intro i hi1 hi2
    have h1 := array_getD_lt s1 #[] hi1
    have h2 := array_getD_lt s2 #[] hi2
    rw [← h1, ← h2]
    exact heq i (by omega)
  subst h; rfl

private theorem cleanFnOnce0_size_le {fns : Array FnInfo} {fn : FnInfo} {sl : Array Instr} :
    (cleanFnOnce0 fns fn sl).size ≤ sl.size := by
  unfold cleanFnOnce0
  dsimp only
  split
  · exact Nat.le_refl _
  · have h1 : (threadLocalJmps 0 sl).size = sl.size := by simp [threadLocalJmps]
    have h2 := fnCfgRel_size_le (peepholeJmpCleanupChecked_rel fns fn (threadLocalJmps 0 sl))
    have h3 := fnCfgRel_size_le
      (pruneAndChainLayoutChecked_rel fns fn
        (peepholeJmpCleanupChecked fns fn (threadLocalJmps 0 sl)))
    have h4 : (threadLocalJmps 0
        (pruneAndChainLayoutChecked fns fn
          (peepholeJmpCleanupChecked fns fn (threadLocalJmps 0 sl)))).size =
        (pruneAndChainLayoutChecked fns fn
          (peepholeJmpCleanupChecked fns fn (threadLocalJmps 0 sl))).size := by
      simp [threadLocalJmps]
    have h5 := fnCfgRel_size_le (peepholeJmpCleanupChecked_rel fns fn
      (threadLocalJmps 0 (pruneAndChainLayoutChecked fns fn
        (peepholeJmpCleanupChecked fns fn (threadLocalJmps 0 sl)))))
    omega

private theorem optThread0_eq_threadLocalJmps (sl : Array Instr) :
    optThread0 sl = threadLocalJmps 0 sl := by
  unfold optThread0
  split
  · next hle =>
    apply Array.ext (by simp [threadLocalJmps])
    intro j hj1 hj2
    have hjs : j < sl.size := by simpa [threadLocalJmps] using hj2
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [threadLocalJmps, Array.getElem_map]
    cases hjt : jmpTgtLocal? 0 sl.size sl[0] with
    | none => rfl
    | some tOff =>
      dsimp only
      obtain ⟨tgt, ht, _, _⟩ := jmpTgtLocal?_eq_some hjt
      have h0 : tOff = 0 := by omega
      subst h0
      have htn : tgt.toNat = 0 := by omega
      have ht0 : tgt = 0 := by apply UInt32.toNat.inj; simp only [UInt32.toNat_zero]; exact htn
      have hch : chaseLocal 0 sl 0 = 0 := by
        unfold chaseLocal
        have hmin : min sl.size 64 = 1 := by omega
        rw [hmin, chaseLocal.go.eq_2, Array.getElem?_eq_getElem hjs]
        dsimp only
        generalize hs0 : sl[0] = ins0 at ht
        cases ins0 with
        | jmp tgt0 =>
          simp only [instrTgt?] at ht; cases ht
          simp only [htn, Nat.sub_zero, bne_self_eq_false, Bool.and_false]
          rfl
        | _ => rfl
      have hzero : UInt32.ofNat (0 + chaseLocal 0 sl 0) = tgt := by
        rw [hch, Nat.zero_add]; exact ht0.symm
      rw [hzero]
      symm
      generalize hsl : sl[0] = ins0 at ht
      cases ins0 <;> simp only [instrTgt?] at ht <;> cases ht <;>
        simp [jmpSetTgt]
  · rfl

private theorem cleanFnOnce0_slice0Wf {fns : Array FnInfo} {fn : FnInfo} {sl : Array Instr}
    (hsw : Slice0Wf fns fn sl) (hsl_lt : sl.size < 2 ^ 32) :
    Slice0Wf fns fn (cleanFnOnce0 fns fn sl) := by
  unfold cleanFnOnce0
  dsimp only
  split
  · exact hsw
  · have h1 : Slice0Wf fns fn (threadLocalJmps 0 sl) := by
      rw [← optThread0_eq_threadLocalJmps]; exact optThread0_slice0Wf hsw hsl_lt
    have h2 := fnCfgRel_slice0Wf h1 (peepholeJmpCleanupChecked_rel fns fn _)
    have h3 := fnCfgRel_slice0Wf h2 (pruneAndChainLayoutChecked_rel fns fn _)
    have hsz3 : (pruneAndChainLayoutChecked fns fn
        (peepholeJmpCleanupChecked fns fn (threadLocalJmps 0 sl))).size < 2 ^ 32 := by
      have ha : (threadLocalJmps 0 sl).size = sl.size := by simp [threadLocalJmps]
      have hb := fnCfgRel_size_le (peepholeJmpCleanupChecked_rel fns fn (threadLocalJmps 0 sl))
      have hc := fnCfgRel_size_le (pruneAndChainLayoutChecked_rel fns fn
        (peepholeJmpCleanupChecked fns fn (threadLocalJmps 0 sl)))
      omega
    let u := pruneAndChainLayoutChecked fns fn
      (peepholeJmpCleanupChecked fns fn (threadLocalJmps 0 sl))
    have h4 : Slice0Wf fns fn (threadLocalJmps 0 u) := by
      rw [← optThread0_eq_threadLocalJmps (sl := u)]; exact optThread0_slice0Wf h3 hsz3
    exact fnCfgRel_slice0Wf h4 (peepholeJmpCleanupChecked_rel fns fn (threadLocalJmps 0 u))

private theorem cleanFnOnce0_eq_steps (fns : Array FnInfo) (fn : FnInfo) (sl : Array Instr) :
    peepholeJmpCleanupChecked fns fn
      (optThread0 (pruneAndChainLayoutChecked fns fn
        (peepholeJmpCleanupChecked fns fn (optThread0 sl)))) =
      cleanFnOnce0 fns fn sl := by
  rw [optThread0_eq_threadLocalJmps sl, optThread0_eq_threadLocalJmps]
  unfold cleanFnOnce0
  dsimp only
  split
  · next hle =>
    have ht1 : threadLocalJmps 0 sl = sl := by
      rw [← optThread0_eq_threadLocalJmps]; unfold optThread0; simp [hle]
    have hp1 : peepholeJmpCleanupChecked fns fn sl = sl := by
      unfold peepholeJmpCleanupChecked; simp [hle]
    have hpr : pruneAndChainLayoutChecked fns fn sl = sl := by
      unfold pruneAndChainLayoutChecked; simp [hle]
    rw [ht1, hp1, hpr, ht1, hp1]
  · rfl

private theorem cleanFnOnce0_of_le_one {fns : Array FnInfo} {fn : FnInfo} {sl : Array Instr}
    (hle : sl.size ≤ 1) : cleanFnOnce0 fns fn sl = sl := by
  unfold cleanFnOnce0; simp [hle]

private theorem cleanFnSlice0_eq_twice (fns : Array FnInfo) (fn : FnInfo) (raw : Array Instr) :
    cleanFnOnce0 fns fn (cleanFnOnce0 fns fn (remapFnSlice raw fn.entry.toNat 0)) =
      cleanFnSlice0 fns fn raw := by
  dsimp only [cleanFnSlice0]
  split
  · next hle => exact cleanFnOnce0_of_le_one hle
  · rfl

private theorem packSlicesZero_cleanRound_sound {P : Prog} (hwf : P.wf = true)
    (slices : Array (Array Instr)) (hsz : slices.size = P.fns.size)
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[]))
    {fn : String} {args : List UInt64} {m m' : Mem 64} {n : Nat} {rs : List UInt64}
    (hrun : AVM.run (packSlicesFor P slices) n
      (AVM.init (packSlicesFor P slices) fn args m) = .done rs m') :
    let slices' := Array.ofFn fun i : Fin P.fns.size =>
      cleanFnOnce0 P.fns P.fns[i.1] (slices.getD i.1 #[])
    ∃ n', AVM.run (packSlicesFor P slices') n'
      (AVM.init (packSlicesFor P slices') fn args m) = .done rs m' := by
  intro slices'
  let s1 := slices.map optThread0
  let s2 := Array.ofFn fun i : Fin P.fns.size =>
    peepholeJmpCleanupChecked P.fns P.fns[i.1] (s1.getD i.1 #[])
  let s3 := Array.ofFn fun i : Fin P.fns.size =>
    pruneAndChainLayoutChecked P.fns P.fns[i.1] (s2.getD i.1 #[])
  let s4 := s3.map optThread0
  let s5 := Array.ofFn fun i : Fin P.fns.size =>
    peepholeJmpCleanupChecked P.fns P.fns[i.1] (s4.getD i.1 #[])
  obtain ⟨n1, hrun1⟩ := packSlicesZero_thread_sound hwf slices hsz htot_lt hsw hrun
  have hsz1 : s1.size = P.fns.size := by simp [s1, hsz]
  have htot1 : prefixSliceSum s1 P.fns.size < 2 ^ 32 := by
    rw [map_optThread0_prefix slices P.fns.size (by omega)]; exact htot_lt
  have hsw1 : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (s1.getD i #[]) := by
    intro i hi
    have hsi : i < s1.size := by simp [s1, hsz, hi]
    have hsl_lt : (slices.getD i #[]).size < 2 ^ 32 :=
      prefixSliceSum_le_total htot_lt hi (hsw i hi).1 |> fun h => by
        have hm := prefixSliceSum_mono slices (i + 1) P.fns.size (by omega)
        simp only [prefixSliceSum] at hm; omega
    rw [array_getD_lt s1 #[] hsi]
    simp only [s1, Array.getElem_map]
    rw [← array_getD_lt slices #[] (by omega)]
    exact optThread0_slice0Wf (hsw i hi) hsl_lt
  have hrel12 : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (s1.getD i #[]) (s2.getD i #[]) := by
    intro i hi
    rw [array_getD_lt s2 #[] (by simp [s2, hi])]
    simpa [s2] using peepholeJmpCleanupChecked_rel P.fns P.fns[i] (s1.getD i #[])
  obtain ⟨n2, hrun2⟩ := packSlicesZero_cfgStep_sound hwf s1 s2 hsz1 (by simp [s2]) htot1 hsw1
    hrel12 hrun1
  have hsz2 : s2.size = P.fns.size := by simp [s2]
  have htot2 : prefixSliceSum s2 P.fns.size < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (prefixSliceSum_mono_fn s1 s2 hrel12 P.fns.size (Nat.le_refl _)) htot1
  have hsw2 : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (s2.getD i #[]) :=
    fun i hi => fnCfgRel_slice0Wf (hsw1 i hi) (hrel12 i hi)
  have hrel23 : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (s2.getD i #[]) (s3.getD i #[]) := by
    intro i hi
    rw [array_getD_lt s3 #[] (by simp [s3, hi])]
    simpa [s3] using pruneAndChainLayoutChecked_rel P.fns P.fns[i] (s2.getD i #[])
  obtain ⟨n3, hrun3⟩ := packSlicesZero_cfgStep_sound hwf s2 s3 hsz2 (by simp [s3]) htot2 hsw2
    hrel23 hrun2
  have hsz3 : s3.size = P.fns.size := by simp [s3]
  have htot3 : prefixSliceSum s3 P.fns.size < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (prefixSliceSum_mono_fn s2 s3 hrel23 P.fns.size (Nat.le_refl _)) htot2
  have hsw3 : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (s3.getD i #[]) :=
    fun i hi => fnCfgRel_slice0Wf (hsw2 i hi) (hrel23 i hi)
  obtain ⟨n4, hrun4⟩ := packSlicesZero_thread_sound hwf s3 hsz3 htot3 hsw3 hrun3
  have hsz4 : s4.size = P.fns.size := by simp [s4, hsz3]
  have htot4 : prefixSliceSum s4 P.fns.size < 2 ^ 32 := by
    rw [map_optThread0_prefix s3 P.fns.size (by omega)]; exact htot3
  have hsw4 : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (s4.getD i #[]) := by
    intro i hi
    have hsi : i < s4.size := by simp [s4, hsz3, hi]
    have hsl_lt : (s3.getD i #[]).size < 2 ^ 32 := by
      have hm := prefixSliceSum_mono s3 (i + 1) P.fns.size (by omega)
      simp only [prefixSliceSum] at hm; omega
    rw [array_getD_lt s4 #[] hsi]
    simp only [s4, Array.getElem_map]
    rw [← array_getD_lt s3 #[] (by simp [s3, hi])]
    exact optThread0_slice0Wf (hsw3 i hi) hsl_lt
  have hrel45 : ∀ i (hi : i < P.fns.size),
      FnCfgRel P.fns P.fns[i] (s4.getD i #[]) (s5.getD i #[]) := by
    intro i hi
    rw [array_getD_lt s5 #[] (by simp [s5, hi])]
    simpa [s5] using peepholeJmpCleanupChecked_rel P.fns P.fns[i] (s4.getD i #[])
  obtain ⟨n5, hrun5⟩ := packSlicesZero_cfgStep_sound hwf s4 s5 hsz4 (by simp [s5]) htot4 hsw4
    hrel45 hrun4
  have hpack_eq : packSlicesFor P s5 = packSlicesFor P slices' := by
    unfold packSlicesFor
    congr 1
    apply packSlicesZero_congr (P := P) s5 slices' (by simp [s5]) (by simp [slices'])
    intro i hi
    rw [array_getD_lt s5 #[] (by simp [s5, hi]), array_getD_lt slices' #[] (by simp [slices', hi])]
    have hs4_i : s4.getD i #[] = optThread0 (s3.getD i #[]) := by
      rw [array_getD_lt s4 #[] (by omega), array_getD_lt s3 #[] (by omega)]
      simp [s4]
    have hs3_i : s3.getD i #[] = pruneAndChainLayoutChecked P.fns P.fns[i] (s2.getD i #[]) := by
      rw [array_getD_lt s3 #[] (by simp [s3, hi])]
      simp [s3]
    have hs2_i : s2.getD i #[] = peepholeJmpCleanupChecked P.fns P.fns[i] (s1.getD i #[]) := by
      rw [array_getD_lt s2 #[] (by simp [s2, hi])]
      simp [s2]
    have hs1_i : s1.getD i #[] = optThread0 (slices.getD i #[]) := by
      rw [array_getD_lt s1 #[] (by omega), array_getD_lt slices #[] (by omega)]
      simp [s1]
    simp only [s5, slices', Array.getElem_ofFn]
    rw [hs4_i, hs3_i, hs2_i, hs1_i]
    exact cleanFnOnce0_eq_steps P.fns P.fns[i] (slices.getD i #[])
  rw [← hpack_eq]
  exact ⟨n5, hrun5⟩

private theorem prefixSliceSum_cleanRound_le {P : Prog} (slices : Array (Array Instr)) :
    ∀ k ≤ P.fns.size,
      prefixSliceSum (Array.ofFn fun i : Fin P.fns.size =>
        cleanFnOnce0 P.fns P.fns[i.1] (slices.getD i.1 #[])) k ≤
        prefixSliceSum slices k := by
  intro k hk
  induction k with
  | zero => simp [prefixSliceSum]
  | succ k' ih =>
    have hlt : k' < P.fns.size := by omega
    have hih := ih (by omega)
    simp only [prefixSliceSum]
    rw [array_getD_lt _ #[] (by simp [hlt])]
    simp only [Array.getElem_ofFn]
    have := cleanFnOnce0_size_le (fns := P.fns) (fn := P.fns[k']) (sl := slices.getD k' #[])
    omega

public theorem cleanProgJmps_fn_spec (P : Prog) (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let fn' := (cleanProgJmps P).fns[idx]?.getD default
    (cleanProgJmps P).findFn name = some idx ∧
    (cleanProgJmps P).fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧
    fn'.retCount = fn.retCount ∧
    fn'.numSlots = fn.numSlots := by
  dsimp only
  by_cases hg : (!P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ totalCodeLen P) = true
  · have hcp : cleanProgJmps P = P := by unfold cleanProgJmps; simp [hg]
    rw [hcp]
    refine ⟨hfind, ?_, ?_, ?_, ?_⟩ <;> simp [hfn]
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
      decide_eq_true_eq] at hg
    have htot_lt : totalCodeLen P < 2 ^ 32 := by omega
    have hidx : idx < P.fns.size := by
      rcases Nat.lt_or_ge idx P.fns.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hfn; cases hfn
    have hfn_eq : P.fns[idx] = fn :=
      Option.some.inj (by rw [← Array.getElem?_eq_getElem hidx, hfn])
    let slices := cleanSlicesSeq P
    let out := packSlicesFor P slices
    by_cases hout : (out.wf && progClosed out) = true
    · have hcp : cleanProgJmps P = out := by
        unfold cleanProgJmps
        have hg_f : (!P.wf || !progClosed P || P.fns.size == 0 ||
            decide (2 ^ 32 ≤ totalCodeLen P)) = false := by
          simp [hg.1.1.1, hg.1.1.2, hg.1.2, show ¬(2 ^ 32 ≤ totalCodeLen P) by omega]
        simp only [hg_f, Bool.false_eq_true, ↓reduceIte]
        dsimp only [out, slices] at hout ⊢
        simp only [hout, ↓reduceIte]
      have hsum0_lt : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32 := by
        rw [prefixSliceSum_initSlices0 P P.fns.size (Nat.le_refl _),
          ← totalCodeLen_eq_prefixOrigSum P]
        exact htot_lt
      let s1 := Array.ofFn fun i : Fin P.fns.size =>
        cleanFnOnce0 P.fns P.fns[i.1] ((initSlices0 P).getD i.1 #[])
      let s2 := Array.ofFn fun i : Fin P.fns.size =>
        cleanFnOnce0 P.fns P.fns[i.1] (s1.getD i.1 #[])
      have hs2_eq : s2 = slices := by
        apply Array.ext (by simp [s2, slices, cleanSlicesSeq])
        intro i hi1 hi2
        have hi_p : i < P.fns.size := by simp only [s2, Array.size_ofFn] at hi1; exact hi1
        simp only [s2, slices, cleanSlicesSeq, Array.getElem_ofFn]
        rw [array_getD_lt s1 #[] (by simp [s1, hi_p])]
        simp only [s1, Array.getElem_ofFn]
        rw [array_getD_lt (initSlices0 P) #[] (by rw [initSlices0, Array.size_ofFn]; exact hi_p)]
        simp only [initSlices0, Array.getElem_ofFn]
        exact cleanFnSlice0_eq_twice P.fns P.fns[i] (extractSlice P.code P.fns[i])
      have htot1_lt : prefixSliceSum s1 P.fns.size < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (prefixSliceSum_cleanRound_le (initSlices0 P) P.fns.size (Nat.le_refl _))
          hsum0_lt
      have htot2_lt : prefixSliceSum slices P.fns.size < 2 ^ 32 := by
        rw [← hs2_eq]
        exact Nat.lt_of_le_of_lt (prefixSliceSum_cleanRound_le s1 P.fns.size (Nat.le_refl _))
          htot1_lt
      obtain ⟨hfnNames, hfns_eq, _, hper⟩ := packSlicesFor_props P slices htot2_lt
      have hidx' : idx < out.fns.size := hfns_eq ▸ hidx
      have hget' : out.fns[idx]? = some out.fns[idx] := Array.getElem?_eq_getElem hidx'
      have hprops := hper idx hidx
      rw [hcp]
      refine ⟨by unfold Prog.findFn; rw [hfnNames]; exact hfind, by simp [hget'], ?_, ?_, ?_⟩
      · simp only [hget', Option.getD_some]; exact hprops.2.2.1.trans (congrArg FnInfo.arity hfn_eq)
      · simp only [hget', Option.getD_some]
        exact hprops.2.2.2.1.trans (congrArg FnInfo.retCount hfn_eq)
      · simp only [hget', Option.getD_some]
        exact hprops.2.2.2.2.1.trans (congrArg FnInfo.numSlots hfn_eq)
    · have hcp : cleanProgJmps P = P := by
        unfold cleanProgJmps
        have hg_f : (!P.wf || !progClosed P || P.fns.size == 0 ||
            decide (2 ^ 32 ≤ totalCodeLen P)) = false := by
          simp [hg.1.1.1, hg.1.1.2, hg.1.2, show ¬(2 ^ 32 ≤ totalCodeLen P) by omega]
        simp only [hg_f, Bool.false_eq_true, ↓reduceIte]
        dsimp only [out, slices] at hout ⊢
        simp only [hout, Bool.false_eq_true, ↓reduceIte]
      rw [hcp]
      refine ⟨hfind, ?_, ?_, ?_, ?_⟩ <;> simp [hfn]

public theorem cleanProgJmps_sound {P : Prog} {fn : String} {args : List UInt64}
    {m m' : Mem 64} {n : Nat} {rs : List UInt64}
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') :
    ∃ n', AVM.run (cleanProgJmps P) n' (AVM.init (cleanProgJmps P) fn args m) = .done rs m' := by
  by_cases hg : (!P.wf || !progClosed P || P.fns.size == 0 || 2 ^ 32 ≤ totalCodeLen P) = true
  · have hcp : cleanProgJmps P = P := by unfold cleanProgJmps; simp [hg]
    rw [hcp]; exact ⟨n, hrun⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
      decide_eq_true_eq] at hg
    have hwf : P.wf = true := hg.1.1.1
    have hc : P.closed = true := by rw [← progClosed_eq_closed P]; exact hg.1.1.2
    have hpos : 0 < P.fns.size := Nat.pos_of_ne_zero (by simpa using hg.1.2)
    have htot_lt : totalCodeLen P < 2 ^ 32 := by omega
    let out := packSlicesFor P (cleanSlicesSeq P)
    by_cases hout : (out.wf && progClosed out) = true
    · have hcp : cleanProgJmps P = out := by
        unfold cleanProgJmps
        have hg_f : (!P.wf || !progClosed P || P.fns.size == 0 ||
            decide (2 ^ 32 ≤ totalCodeLen P)) = false := by
          simp [hg.1.1.1, hg.1.1.2, hg.1.2, show ¬(2 ^ 32 ≤ totalCodeLen P) by omega]
        simp only [hg_f, Bool.false_eq_true, ↓reduceIte]
        dsimp only [out] at hout ⊢
        simp only [hout, ↓reduceIte]
      have hsum0_lt : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32 := by
        rw [prefixSliceSum_initSlices0 P P.fns.size (Nat.le_refl _),
          ← totalCodeLen_eq_prefixOrigSum P]
        exact htot_lt
      let s0 := initSlices0 P
      have hsz0 : s0.size = P.fns.size := by simp [s0, initSlices0]
      have hsw0 : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (s0.getD i #[]) := by
        intro i hi
        dsimp only [s0]
        exact initSlices0_wf hwf hc i hi
      obtain ⟨n0, hrun0⟩ := packSlicesZero_init hwf hc hpos htot_lt hrun
      let s1 := Array.ofFn fun i : Fin P.fns.size =>
        cleanFnOnce0 P.fns P.fns[i.1] (s0.getD i.1 #[])
      obtain ⟨n1, hrun1⟩ := packSlicesZero_cleanRound_sound hwf s0 hsz0 hsum0_lt hsw0 hrun0
      have hsz1 : s1.size = P.fns.size := by simp [s1]
      have htot1_lt : prefixSliceSum s1 P.fns.size < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (prefixSliceSum_cleanRound_le s0 P.fns.size (Nat.le_refl _)) hsum0_lt
      have hsw1 : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (s1.getD i #[]) := by
        intro i hi
        rw [array_getD_lt s1 #[] (by simp [s1, hi])]
        simp only [s1, Array.getElem_ofFn]
        have hsl_lt : (s0.getD i #[]).size < 2 ^ 32 := by
          have hm := prefixSliceSum_mono s0 (i + 1) P.fns.size (by omega)
          dsimp only [s0] at hm ⊢
          simp only [prefixSliceSum] at hm; omega
        exact cleanFnOnce0_slice0Wf (hsw0 i hi) hsl_lt
      let s2 := Array.ofFn fun i : Fin P.fns.size =>
        cleanFnOnce0 P.fns P.fns[i.1] (s1.getD i.1 #[])
      obtain ⟨n2, hrun2⟩ := packSlicesZero_cleanRound_sound hwf s1 hsz1 htot1_lt hsw1 hrun1
      have hs2_eq : s2 = cleanSlicesSeq P := by
        apply Array.ext (by simp [s2, cleanSlicesSeq])
        intro i hi1 hi2
        have hi_p : i < P.fns.size := by simp only [s2, Array.size_ofFn] at hi1; exact hi1
        simp only [s2, cleanSlicesSeq, Array.getElem_ofFn]
        rw [array_getD_lt s1 #[] (by simp [s1, hi_p])]
        simp only [s1, Array.getElem_ofFn, s0]
        rw [array_getD_lt (initSlices0 P) #[] (by rw [initSlices0, Array.size_ofFn]; exact hi_p)]
        simp only [initSlices0, Array.getElem_ofFn]
        exact cleanFnSlice0_eq_twice P.fns P.fns[i] (extractSlice P.code P.fns[i])
      rw [hcp]
      change ∃ n', AVM.run out n' (AVM.init out fn args m) = .done rs m'
      dsimp only [out]; rw [← hs2_eq]; exact ⟨n2, hrun2⟩
    · have hcp : cleanProgJmps P = P := by
        unfold cleanProgJmps
        have hg_f : (!P.wf || !progClosed P || P.fns.size == 0 ||
            decide (2 ^ 32 ≤ totalCodeLen P)) = false := by
          simp [hg.1.1.1, hg.1.1.2, hg.1.2, show ¬(2 ^ 32 ≤ totalCodeLen P) by omega]
        simp only [hg_f, Bool.false_eq_true, ↓reduceIte]
        dsimp only [out] at hout ⊢
        simp only [hout, Bool.false_eq_true, ↓reduceIte]
      rw [hcp]; exact ⟨n, hrun⟩

end LeanQbe.T.FastInterp
