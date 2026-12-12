/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.SlotAllocCopyProp
public import LeanQbe.T.FastInterp.RB64.SlotAlloc
public import LeanQbe.T.FastInterp.RB64.ProgPassSim
public import LeanQbe.T.FastInterp.RB64.SlotAllocCertLemmas

/-!
# Specialized Step & Certificate Edge Lemmas (`LeanQbe.T.FastInterp.RB64.SlotAllocSpecLemmas`)

Helper lemmas (`<= std3`, `0` `FastInterp.Instr`/`CallBank` imports, `< 2.0 MB` pub `.olean`)
for `LeanQbe.T.FastInterp.RB64.SlotAllocLemmas`:
1. `checkFnSlotAlloc_props`: validator property extraction.
2. `step_spec_noncall_sim`: full `checkSpecWithUses` step simulation (`remapSlots`,
   `evalConstInstr`, folded `jmp`, `checkCoreSpec`, `checkOptSpec`).
3. Direct empty-row-aware `#[]` certificate transfer (`nextOutVCFast_ok`, `nextOutPhysFast_ok`,
   `edge_cert_transfer`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

public theorem checkFnSlotAlloc_props {fns : Array FnInfo} {fn : FnInfo} {newNumSlots : UInt16}
    {slice pre : Array Instr} {liveIn : Array (Array Bool)} {cmap : Array (Array Slot)}
    {pcMap : Array Nat}
    (h : checkFnSlotAlloc fns fn newNumSlots slice liveIn cmap pre pcMap = true) :
    0 < slice.size ∧
    0 < pre.size ∧
    fn.arity.toNat ≤ newNumSlots.toNat ∧
    pcMap.size = slice.size ∧
    cmap.size = slice.size ∧
    pcMap.getD 0 0 = 0 ∧
    (pre.getD (pre.size - 1) .trap).isTerminator = true ∧
    (∀ k, k < slice.size →
      pcMap.getD k 0 < pre.size ∧
      (cmap.getD k #[]).size = fn.numSlots.toNat ∧
      ∀ v, v < fn.numSlots.toNat → (liveIn.getD k #[]).getD v false = true →
        ((cmap.getD k #[]).getD v 0).toNat < newNumSlots.toNat) ∧
    (∀ v, v < fn.numSlots.toNat → (liveIn.getD 0 #[]).getD v false = true →
      v < fn.arity.toNat ∧ ((cmap.getD 0 #[]).getD v 0).toNat = v) ∧
    (∀ j, j < pre.size →
      (pre.getD j .trap).wf fns { fn with numSlots := newNumSlots } = true ∧
      ∀ tgt, (pre.getD j .trap).tgt? = some tgt →
        fn.entry.toNat ≤ tgt.toNat ∧ tgt.toNat - fn.entry.toNat < slice.size) ∧
    checkFnCopyProp fns fn { fn with numSlots := newNumSlots }
      slice pre liveIn cmap pcMap = true := by
  unfold checkFnSlotAlloc at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' := (allBelow_iff slice.size _).mp h8 k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk'
    refine ⟨hk'.1.1, hk'.1.2, fun v hv hl => ?_⟩
    have hv' := (allBelow_iff fn.numSlots.toNat _).mp hk'.2 v hv
    simp only [hl, ↓reduceIte, decide_eq_true_eq] at hv'
    exact hv'
  · intro v hv hl
    have hv' := (allBelow_iff fn.numSlots.toNat _).mp h9 v hv
    simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv'
    exact hv'
  · intro j hj
    have hj' := (allBelow_iff pre.size _).mp h10 j hj
    simp only [Bool.and_eq_true] at hj'
    refine ⟨hj'.1, fun tgt htgt => ?_⟩
    have hq := hj'.2
    dsimp only [instrTgt?] at hq
    rw [htgt] at hq
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hq
  · have h0 := (allBelow_iff slice.size _).mp h11 0 h1
    dsimp only [checkSlotInst] at h0
    exact h0

/-! ## 2. Specialized Non-Call Step Simulation (`step_spec_noncall_sim`) -/

private theorem false_ne_true_absurd {P : Prop} (h : false = true) : P := by cases h

private theorem none_ne_some_absurd {α : Type _} {x : α} {P : Prop}
    (h : (none : Option α) = some x) : P := by cases h

private theorem coreOp_eq_of_beq {a b : CoreOp} (h : (a == b) = true) : a = b := by
  have hidx : a.ctorIdx = b.ctorIdx := by
    dsimp only [BEq.beq, instBEqCoreOp, instBEqCoreOp.beq] at h
    cases hdec : a.ctorIdx.decEq b.ctorIdx with
    | isFalse _ => rw [hdec] at h; cases h
    | isTrue h' => exact h'
  revert h
  cases a <;>
    (refine CoreOp.ctorElim (motive := fun x => (_ == x) = true → _ = x) _ b hidx ?_
     refine ⟨?_⟩
     dsimp only
     intros
     rename_i hbeq
     try dsimp only [BEq.beq, instBEqCoreOp, instBEqCoreOp.beq, CoreOp.ctorIdx] at hbeq
     try simp only [Bool.and_eq_true, decide_eq_true_eq] at hbeq
     repeat' (first | (rcases hbeq with ⟨rfl, hbeq⟩) | (rcases hbeq with ⟨hbeq, rfl⟩) | subst hbeq)
     rfl)

private theorem optOp_eq_of_beq {a b : OptOp} (h : (a == b) = true) : a = b := by
  have hidx : a.ctorIdx = b.ctorIdx := by
    dsimp only [BEq.beq, instBEqOptOp, instBEqOptOp.beq] at h
    cases hdec : a.ctorIdx.decEq b.ctorIdx with
    | isFalse _ => rw [hdec] at h; cases h
    | isTrue h' => exact h'
  revert h
  cases a <;>
    (refine OptOp.ctorElim (motive := fun x => (_ == x) = true → _ = x) _ b hidx ?_
     refine ⟨?_⟩
     dsimp only
     intros
     rename_i hbeq
     try dsimp only [BEq.beq, instBEqOptOp, instBEqOptOp.beq, OptOp.ctorIdx] at hbeq
     try simp only [Bool.and_eq_true, decide_eq_true_eq] at hbeq
     repeat' (first | (rcases hbeq with ⟨rfl, hbeq⟩) | (rcases hbeq with ⟨hbeq, rfl⟩) | subst hbeq)
     rfl)

private theorem amodeOp_eq_of_beq {a b : AmodeOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first
    | cases h
    | (dsimp only [BEq.beq, instBEqAmodeOp, instBEqAmodeOp.beq] at h
       try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
       repeat' (first | (rcases h with ⟨rfl, h⟩) | (rcases h with ⟨h, rfl⟩) | subst h)
       rfl)

private theorem fbrOp_eq_of_beq {a b : FbrOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first
    | cases h
    | (dsimp only [BEq.beq, instBEqFbrOp, instBEqFbrOp.beq] at h
       try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
       repeat' (first | (rcases h with ⟨rfl, h⟩) | (rcases h with ⟨h, rfl⟩) | subst h)
       rfl)

public theorem instr_eq_of_beq {a b : Instr} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  · exact congrArg Instr.core (coreOp_eq_of_beq h)
  · cases h
  · cases h
  · cases h
  · cases h
  · exact congrArg Instr.opt (optOp_eq_of_beq h)
  · cases h
  · cases h
  · cases h
  · cases h
  · exact congrArg Instr.amode (amodeOp_eq_of_beq h)
  · cases h
  · cases h
  · cases h
  · cases h
  · exact congrArg Instr.fbr (fbrOp_eq_of_beq h)

private theorem comm_bin_spec_aux {ns ns' : Nat} {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)} {f f' : List UInt64}
    {a b a' : Slot} {imm : UInt64} {op : UInt64 → UInt64 → UInt64}
    (hcomm : ∀ x y, op x y = op y x)
    (ha : a.toNat < ns) (hb : b.toNat < ns)
    (hlA : lrow.getD a.toNat false = true) (hlB : lrow.getD b.toNat false = true)
    (hfr : CertFrameRel ns ns' lrow row vc df pc pe f f')
    (hc : ((vc.getD b.toNat none == some imm && a' == row.getD a.toNat 0 &&
            !(df.getD a.toNat false)) ||
           (vc.getD a.toNat none == some imm && a' == row.getD b.toNat 0 &&
            !(df.getD b.toNat false))) = true) :
    op (AVM.frameGet f a) (AVM.frameGet f b) = op (AVM.frameGet f' a') imm := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨hvb, rfl⟩, hma⟩ | ⟨⟨hva, rfl⟩, hmb⟩
  · dsimp only [AVM.frameGet]
    rw [hfr.vc_ok b.toNat hb imm hvb, (hfr.agree a.toNat ha hlA hma).2]
  · dsimp only [AVM.frameGet]
    rw [hcomm, hfr.vc_ok a.toNat ha imm hva, (hfr.agree b.toNat hb hlB hmb).2]

private theorem u64_add_comm (x y : UInt64) : x + y = y + x := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.add_comm _ _

private theorem u64_mul_comm (x y : UInt64) : x * y = y * x := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.mul_comm _ _

private theorem u64_and_comm (x y : UInt64) : x &&& y = y &&& x := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.and_comm _ _

private theorem u64_or_comm (x y : UInt64) : x ||| y = y ||| x := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.or_comm _ _

private theorem u64_xor_comm (x y : UInt64) : x ^^^ y = y ^^^ x := by
  apply UInt64.eq_of_toBitVec_eq; exact BitVec.xor_comm _ _

private theorem br_cmp_eq_aux {ns ns' : Nat} {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)} {f f' : List UInt64}
    {a b a' : Slot} {imm : UInt64}
    (ha : a.toNat < ns) (hb : b.toNat < ns)
    (hlA : lrow.getD a.toNat false = true) (hlB : lrow.getD b.toNat false = true)
    (hfr : CertFrameRel ns ns' lrow row vc df pc pe f f')
    (hc : ((vc.getD b.toNat none == some imm && a' == row.getD a.toNat 0 &&
        !(df.getD a.toNat false)) ||
       (vc.getD a.toNat none == some imm && a' == row.getD b.toNat 0 &&
        !(df.getD b.toNat false))) = true) :
    (AVM.frameGet f a == AVM.frameGet f b) = (AVM.frameGet f' a' == imm) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨hvb, rfl⟩, hma⟩ | ⟨⟨hva, rfl⟩, hmb⟩
  · dsimp only [AVM.frameGet]
    rw [hfr.vc_ok b.toNat hb imm hvb, (hfr.agree a.toNat ha hlA hma).2]
  · dsimp only [AVM.frameGet]
    rw [hfr.vc_ok a.toNat ha imm hva, (hfr.agree b.toNat hb hlB hmb).2]
    by_cases h0 : f'.getD (row.getD b.toNat 0).toNat 0 = imm
    · rw [h0]
    · simp only [beq_false_of_ne h0, beq_false_of_ne (Ne.symm h0)]

private theorem br_branch_mk {fns fns' : Array FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64} {pcMap : Array Nat}
    {s s'A : AVM.State} {c : CoreOp} {ins' : Instr} {tgt' : UInt32}
    {k entry newEntry : Nat} {cnd : Bool}
    (ht : c.tgt? = some tgt') (hnt : ins'.isTerminator = false)
    (hlo : entry ≤ tgt'.toNat)
    (htrue : cnd = true →
      execCore fns c s callTables sp roBase =
        .next { s with pc := entry + (tgt'.toNat - entry), frame := s.frame, mem := s.mem } ∧
      execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase = .next
        { s'A with
          pc := newEntry + pcMap.getD (tgt'.toNat - entry) 0
          frame := s'A.frame, mem := s.mem })
    (hfalse : cnd = false →
      execCore fns c s callTables sp roBase =
        .next { s with pc := entry + (k + 1), frame := s.frame, mem := s.mem } ∧
      execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
        .next { s'A with pc := s'A.pc + 1, frame := s'A.frame, mem := s.mem })
    (hd0 : c.def0? = none) (hd1 : c.def1? = none)
    (hd0' : instrDef0? ins' = none) (hd1' : instrDef1? ins' = none) :
    let insR := remapInstr pcMap entry newEntry ins'
    ∃ f1 f1' m1 nextOff taken,
      execCore fns c s callTables sp roBase =
        .next { s with pc := entry + nextOff, frame := f1, mem := m1 } ∧
      execIns fns' insR s'A callTables sp roBase =
        .next { s'A with
          pc := if taken then newEntry + pcMap.getD nextOff 0 else s'A.pc + 1
          frame := f1', mem := m1 } ∧
      (taken = false → nextOff = k + 1 ∧ ins'.isTerminator = false) ∧
      (taken = true → ∃ tgt, c.tgt? = some tgt ∧ nextOff = tgt.toNat - entry) ∧
      (f1 = s.frame ∧ f1' = s'A.frame ∧ c.def0? = none ∧ c.def1? = none ∧
        instrDef0? ins' = none ∧ instrDef1? ins' = none) := by
  let _ := hlo
  cases hc : cnd with
  | true =>
    obtain ⟨h1, h2⟩ := htrue hc
    exact ⟨s.frame, s'A.frame, s.mem, tgt'.toNat - entry, true, h1, h2,
      (fun h => by cases h), fun _ => ⟨tgt', ht, rfl⟩, ⟨rfl, rfl, hd0, hd1, hd0', hd1'⟩⟩
  | false =>
    obtain ⟨h1, h2⟩ := hfalse hc
    exact ⟨s.frame, s'A.frame, s.mem, k + 1, false, h1, h2,
      fun _ => ⟨rfl, hnt⟩, (fun h => by cases h), ⟨rfl, rfl, hd0, hd1, hd0', hd1'⟩⟩

private theorem checkCoreSpec_beq_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 a b : Slot} {tgt : UInt32} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.beq a b tgt) ins' = true) :
    (∃ a' tgt', ins' = .core (.beqz a' tgt')) ∨
    (∃ a' imm tgt', ins' = .fbr (.jeqi a' imm tgt')) := by
  cases ins' with
  | core c' => cases c' <;> first | exact Or.inl ⟨_, _, rfl⟩ | exact false_ne_true_absurd h
  | fbr f' => cases f' <;> first | exact Or.inr ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_bne_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 a b : Slot} {tgt : UInt32} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.bne a b tgt) ins' = true) :
    ∃ a' imm tgt', ins' = .fbr (.jnei a' imm tgt') := by
  cases ins' with
  | fbr f' => cases f' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | core _ | opt _ | amode _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_br_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {c : CoreOp} {ins' : Instr}
    {d0 : Slot} {k n preSize entry newEntry : Nat}
    (hs_pc : s.pc = entry + k)
    (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hwf : c.wf fns fn = true)
    (huseL : c.forEachUse fns fn (fun u => lrow.getD u false) = true)
    (hsp : checkCoreSpec (fun sl => vc.getD sl.toNat none)
      (fun sl => !(df.getD sl.toNat false)) (fun sl => row.getD sl.toNat 0) d0 c ins' = true)
    (hfit : newEntry + preSize < 2 ^ 32)
    (htgt : ∀ tgt, ins'.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize)
    (hbrC : (∃ a b tgt, c = .beq a b tgt) ∨ (∃ a b tgt, c = .bne a b tgt)) :
    let insR := remapInstr pcMap entry newEntry ins'
    ∃ f1 f1' m1 nextOff taken,
      execCore fns c s callTables sp roBase =
        .next { s with pc := entry + nextOff, frame := f1, mem := m1 } ∧
      execIns fns' insR s'A callTables sp roBase =
        .next { s'A with
          pc := if taken then newEntry + pcMap.getD nextOff 0 else s'A.pc + 1
          frame := f1', mem := m1 } ∧
      (taken = false → nextOff = k + 1 ∧ ins'.isTerminator = false) ∧
      (taken = true → ∃ tgt, c.tgt? = some tgt ∧ nextOff = tgt.toNat - entry) ∧
      (f1 = s.frame ∧ f1' = s'A.frame ∧ c.def0? = none ∧ c.def1? = none ∧
        instrDef0? ins' = none ∧ instrDef1? ins' = none) := by
  rcases hbrC with ⟨a, b, tgt, rfl⟩ | ⟨a, b, tgt, rfl⟩
  · dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    rcases checkCoreSpec_beq_inv hsp with ⟨a', tgt', rfl⟩ | ⟨a', imm, tgt', rfl⟩
    · dsimp only [checkCoreSpec] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      rcases hsp with ⟨rfl, hcond⟩
      have heq := br_cmp_eq_aux hwf.1.1 hwf.1.2 huseL.1 huseL.2 hfr hcond
      obtain ⟨hlo, hhi, hpm⟩ := htgt tgt' rfl
      refine br_branch_mk rfl rfl hlo (cnd := AVM.frameGet s.frame a == AVM.frameGet s.frame b)
        (fun hcnd => ⟨by
          dsimp only [execCore]; simp only [hcnd, ↓reduceIte, Nat.add_sub_cancel' hlo],
          by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]
             simp only [← heq, hcnd, ↓reduceIte, remapTgt_toNat hlo hhi hpm hfit, hmem]⟩)
        (fun hcnd => ⟨by
        dsimp only [execCore]
        simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hs_pc, Nat.add_assoc],
          by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]
             simp only [← heq, hcnd, Bool.false_eq_true, ↓reduceIte, hmem]⟩)
        rfl rfl rfl rfl
    · dsimp only [checkCoreSpec] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      rcases hsp with ⟨rfl, hcond⟩
      have heq := br_cmp_eq_aux hwf.1.1 hwf.1.2 huseL.1 huseL.2 hfr hcond
      obtain ⟨hlo, hhi, hpm⟩ := htgt tgt' rfl
      refine br_branch_mk rfl rfl hlo (cnd := AVM.frameGet s.frame a == AVM.frameGet s.frame b)
        (fun hcnd => ⟨by
          dsimp only [execCore]; simp only [hcnd, ↓reduceIte, Nat.add_sub_cancel' hlo],
          by dsimp only [remapInstr, FbrOp.remapTgt, execIns, execFbr]
             simp only [← heq, hcnd, ↓reduceIte, remapTgt_toNat hlo hhi hpm hfit, hmem]⟩)
        (fun hcnd => ⟨by
        dsimp only [execCore]
        simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hs_pc, Nat.add_assoc],
          by dsimp only [remapInstr, FbrOp.remapTgt, execIns, execFbr]
             simp only [← heq, hcnd, Bool.false_eq_true, ↓reduceIte, hmem]⟩)
        rfl rfl rfl rfl
  · dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    obtain ⟨a', imm, tgt', rfl⟩ := checkCoreSpec_bne_inv hsp
    dsimp only [checkCoreSpec] at hsp
    simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq : (AVM.frameGet s.frame a != AVM.frameGet s.frame b) =
        (AVM.frameGet s'A.frame a' != imm) := by
      simpa [bne] using congrArg (!·) (br_cmp_eq_aux hwf.1.1 hwf.1.2 huseL.1 huseL.2 hfr hcond)
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt' rfl
    refine br_branch_mk rfl rfl hlo (cnd := AVM.frameGet s.frame a != AVM.frameGet s.frame b)
      (fun hcnd => ⟨by dsimp only [execCore]; simp only [hcnd, ↓reduceIte, Nat.add_sub_cancel' hlo],
        by dsimp only [remapInstr, FbrOp.remapTgt, execIns, execFbr]
           simp only [← heq, hcnd, ↓reduceIte, remapTgt_toNat hlo hhi hpm hfit, hmem]⟩)
      (fun hcnd => ⟨by
        dsimp only [execCore]
        simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hs_pc, Nat.add_assoc],
        by dsimp only [remapInstr, FbrOp.remapTgt, execIns, execFbr]
           simp only [← heq, hcnd, Bool.false_eq_true, ↓reduceIte, hmem]⟩)
      rfl rfl rfl rfl

private abbrev CoreSpecPost (fns fns' : Array FnInfo) (callTables : Array (Array UInt32))
    (sp roBase : UInt64) (pcMap : Array Nat)
    (s s'A : AVM.State) (c : CoreOp) (ins' : Instr) (d0 : Slot)
    (k entry newEntry : Nat) : Prop :=
  let insR := remapInstr pcMap entry newEntry ins'
  ∃ f1 f1' m1 nextOff taken,
    execCore fns c s callTables sp roBase =
      .next { s with pc := entry + nextOff, frame := f1, mem := m1 } ∧
    execIns fns' insR s'A callTables sp roBase =
      .next { s'A with
        pc := if taken then newEntry + pcMap.getD nextOff 0 else s'A.pc + 1
        frame := f1', mem := m1 } ∧
    (taken = false → nextOff = k + 1 ∧ ins'.isTerminator = false) ∧
    (taken = true → ∃ tgt, c.tgt? = some tgt ∧ nextOff = tgt.toNat - entry) ∧
    ((f1 = s.frame ∧ f1' = s'A.frame ∧ c.def0? = none ∧ c.def1? = none ∧
       instrDef0? ins' = none ∧ instrDef1? ins' = none) ∨
     (∃ sd0 v, c.def0? = some sd0 ∧ c.def1? = none ∧
       instrDef0? ins' = some d0 ∧ instrDef1? ins' = none ∧
       f1 = AVM.frameSet s.frame sd0 v ∧ f1' = AVM.frameSet s'A.frame d0 v))

private theorem checkCoreSpec_set1_mk {fns fns' : Array FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64} {pcMap : Array Nat}
    {s s'A : AVM.State} {c : CoreOp} {ins' : Instr} {sd0 d0 : Slot} {v : UInt64}
    {k entry newEntry : Nat}
    (hc : execCore fns c s callTables sp roBase =
      .next { s with pc := entry + (k + 1), frame := AVM.frameSet s.frame sd0 v, mem := s.mem })
    (hins : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 v, mem := s.mem })
    (hnt : ins'.isTerminator = false)
    (hd0 : c.def0? = some sd0) (hd1 : c.def1? = none)
    (hd0' : instrDef0? ins' = some d0) (hd1' : instrDef1? ins' = none) :
    CoreSpecPost fns fns' callTables sp roBase pcMap s s'A c ins' d0 k entry newEntry :=
  ⟨_, _, s.mem, k + 1, false, hc, hins, fun _ => ⟨rfl, hnt⟩, (fun h => by cases h),
    Or.inr ⟨sd0, v, hd0, hd1, hd0', hd1', rfl, rfl⟩⟩

private theorem shift_spec_aux {ns ns' : Nat} {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)} {f f' : List UInt64}
    {a b a' : Slot} {amt : UInt8} {m1 rhs : UInt64}
    (op : UInt64 → UInt64 → UInt64)
    (hm : ∀ {y : UInt64}, (y &&& m1).toNat = amt.toNat → y &&& m1 = rhs)
    (ha : a.toNat < ns) (hb : b.toNat < ns)
    (hlA : lrow.getD a.toNat false = true)
    (hfr : CertFrameRel ns ns' lrow row vc df pc pe f f')
    (hc : (match vc.getD b.toNat none with
      | some y => (y &&& m1).toNat == amt.toNat && a' == row.getD a.toNat 0 &&
        !(df.getD a.toNat false)
      | none => false) = true) :
    op (AVM.frameGet f a) (AVM.frameGet f b &&& m1) = op (AVM.frameGet f' a') rhs := by
  cases hvb : vc.getD b.toNat none with
  | none => rw [hvb] at hc; cases hc
  | some y =>
    rw [hvb] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨hamt, rfl⟩, hma⟩
    dsimp only [AVM.frameGet]
    rw [hfr.vc_ok b.toNat hb y hvb, (hfr.agree a.toNat ha hlA hma).2, hm hamt]

private theorem checkCoreSpec_addi_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.add d a b) ins' = true) :
    ∃ d0' a' imm, ins' = .core (.addi d0' a' imm) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_addizw_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.addzw d a b) ins' = true) :
    ∃ d0' a' imm, ins' = .core (.addizw d0' a' imm) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_sub_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.sub d a b) ins' = true) :
    (∃ d0' a' imm, ins' = .opt (.subi d0' a' imm)) ∨
    (∃ d0' b', ins' = .core (.neg d0' b')) := by
  cases ins' with
  | opt o' => cases o' <;> first | exact Or.inl ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | core c' => cases c' <;> first | exact Or.inr ⟨_, _, rfl⟩ | exact false_ne_true_absurd h
  | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_subzw_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.subzw d a b) ins' = true) :
    (∃ d0' a' imm, ins' = .opt (.subizw d0' a' imm)) ∨
    (∃ d0' b', ins' = .opt (.negzw d0' b')) := by
  cases ins' with
  | opt o' =>
    cases o' <;> first
      | exact Or.inl ⟨_, _, _, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩ | exact false_ne_true_absurd h
  | core _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_muli_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.mul d a b) ins' = true) :
    ∃ d0' a' imm, ins' = .opt (.muli d0' a' imm) := by
  cases ins' with
  | opt o' => cases o' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | core _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_mulizw_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.mulzw d a b) ins' = true) :
    ∃ d0' a' imm, ins' = .opt (.mulizw d0' a' imm) := by
  cases ins' with
  | opt o' => cases o' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | core _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_andi_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.and d a b) ins' = true) :
    ∃ d0' a' imm, ins' = .core (.andi d0' a' imm) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_ori_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.or d a b) ins' = true) :
    ∃ d0' a' imm, ins' = .core (.ori d0' a' imm) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_xori_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.xor d a b) ins' = true) :
    ∃ d0' a' imm, ins' = .core (.xori d0' a' imm) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_slli_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.sll d a b) ins' = true) :
    ∃ d0' a' amt, ins' = .core (.slli d0' a' amt) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_sllizw_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.sllzw d a b) ins' = true) :
    ∃ d0' a' amt, ins' = .core (.sllizw d0' a' amt) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_srl_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.srl d a b) ins' = true) :
    ∃ d0' a' amt, ins' = .core (.srli d0' a' amt) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_srlzw_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.srlzw d a b) ins' = true) :
    ∃ d0' a' amt, ins' = .core (.srli d0' a' amt) := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_mov_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 d cond a b : Slot} {ins' : Instr}
    (h : checkCoreSpec vc matOk src d0 (.select d cond a b) ins' = true) :
    ∃ d0' x', ins' = .core (.mov d0' x') := by
  cases ins' with
  | core c' => cases c' <;> first | exact ⟨_, _, rfl⟩ | exact false_ne_true_absurd h
  | opt _ | amode _ | fbr _ => exact false_ne_true_absurd h

private theorem checkCoreSpec_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {c : CoreOp} {ins' : Instr}
    {d0 : Slot} {k n preSize entry newEntry : Nat}
    (hs_pc : s.pc = entry + k)
    (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hwf : c.wf fns fn = true)
    (huseL : c.forEachUse fns fn (fun u => lrow.getD u false) = true)
    (hsp : checkCoreSpec (fun sl => vc.getD sl.toNat none)
      (fun sl => !(df.getD sl.toNat false)) (fun sl => row.getD sl.toNat 0) d0 c ins' = true)
    (hfit : newEntry + preSize < 2 ^ 32)
    (htgt : ∀ tgt, ins'.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize) :
    CoreSpecPost fns fns' callTables sp roBase pcMap s s'A c ins' d0 k entry newEntry := by
  cases c with
  | add d a b =>
    obtain ⟨d0', a', imm, rfl⟩ := checkCoreSpec_addi_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := comm_bin_spec_aux u64_add_comm hwf.1.2 hwf.2 huseL.1 huseL.2 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | addzw d a b =>
    obtain ⟨d0', a', imm, rfl⟩ := checkCoreSpec_addizw_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := comm_bin_spec_aux (op := fun x y => (x + y) &&& mask32)
      (fun x y => by rw [u64_add_comm]) hwf.1.2 hwf.2 huseL.1 huseL.2 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | sub d a b =>
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    rcases checkCoreSpec_sub_inv hsp with ⟨d0', a', imm, rfl⟩ | ⟨d0', b', rfl⟩
    · dsimp only [checkCoreSpec] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsp
      rcases hsp with ⟨⟨⟨rfl, hvb⟩, rfl⟩, hma⟩
      have heq : AVM.frameGet s.frame a - AVM.frameGet s.frame b =
          AVM.frameGet s'A.frame (row.getD a.toNat 0) - imm := by
        dsimp only [AVM.frameGet]
        rw [hfr.vc_ok b.toNat hwf.2 imm hvb, (hfr.agree a.toNat hwf.1.2 huseL.1 hma).2]
      exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
        (by dsimp only [remapInstr, execIns, execOpt]; rw [← heq, hmem]) rfl rfl rfl rfl rfl
    · dsimp only [checkCoreSpec] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsp
      rcases hsp with ⟨⟨⟨rfl, hva⟩, rfl⟩, hmb⟩
      have heq : AVM.frameGet s.frame a - AVM.frameGet s.frame b =
          0 - AVM.frameGet s'A.frame (row.getD b.toNat 0) := by
        dsimp only [AVM.frameGet]
        rw [hfr.vc_ok a.toNat hwf.1.2 0 hva, (hfr.agree b.toNat hwf.2 huseL.2 hmb).2]
      exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
        (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
        rfl rfl rfl rfl rfl
  | subzw d a b =>
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    rcases checkCoreSpec_subzw_inv hsp with ⟨d0', a', imm, rfl⟩ | ⟨d0', b', rfl⟩
    · dsimp only [checkCoreSpec] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsp
      rcases hsp with ⟨⟨⟨rfl, hvb⟩, rfl⟩, hma⟩
      have heq : (AVM.frameGet s.frame a - AVM.frameGet s.frame b) &&& mask32 =
          (AVM.frameGet s'A.frame (row.getD a.toNat 0) - imm) &&& mask32 := by
        dsimp only [AVM.frameGet]
        rw [hfr.vc_ok b.toNat hwf.2 imm hvb, (hfr.agree a.toNat hwf.1.2 huseL.1 hma).2]
      exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
        (by dsimp only [remapInstr, execIns, execOpt]; rw [← heq, hmem]) rfl rfl rfl rfl rfl
    · dsimp only [checkCoreSpec] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsp
      rcases hsp with ⟨⟨⟨rfl, hva⟩, rfl⟩, hmb⟩
      have heq : (AVM.frameGet s.frame a - AVM.frameGet s.frame b) &&& mask32 =
          (0 - AVM.frameGet s'A.frame (row.getD b.toNat 0)) &&& mask32 := by
        dsimp only [AVM.frameGet]
        rw [hfr.vc_ok a.toNat hwf.1.2 0 hva, (hfr.agree b.toNat hwf.2 huseL.2 hmb).2]
      exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
        (by dsimp only [remapInstr, execIns, execOpt]; rw [← heq, hmem]) rfl rfl rfl rfl rfl
  | mul d a b =>
    obtain ⟨d0', a', imm, rfl⟩ := checkCoreSpec_muli_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := comm_bin_spec_aux u64_mul_comm hwf.1.2 hwf.2 huseL.1 huseL.2 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, execIns, execOpt]; rw [← heq, hmem]) rfl rfl rfl rfl rfl
  | mulzw d a b =>
    obtain ⟨d0', a', imm, rfl⟩ := checkCoreSpec_mulizw_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := comm_bin_spec_aux (op := fun x y => (x * y) &&& mask32)
      (fun x y => by rw [u64_mul_comm]) hwf.1.2 hwf.2 huseL.1 huseL.2 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, execIns, execOpt]; rw [← heq, hmem]) rfl rfl rfl rfl rfl
  | and d a b =>
    obtain ⟨d0', a', imm, rfl⟩ := checkCoreSpec_andi_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := comm_bin_spec_aux u64_and_comm hwf.1.2 hwf.2 huseL.1 huseL.2 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | or d a b =>
    obtain ⟨d0', a', imm, rfl⟩ := checkCoreSpec_ori_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := comm_bin_spec_aux u64_or_comm hwf.1.2 hwf.2 huseL.1 huseL.2 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | xor d a b =>
    obtain ⟨d0', a', imm, rfl⟩ := checkCoreSpec_xori_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := comm_bin_spec_aux u64_xor_comm hwf.1.2 hwf.2 huseL.1 huseL.2 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | sll d a b =>
    obtain ⟨d0', a', amt, rfl⟩ := checkCoreSpec_slli_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := shift_spec_aux (· <<< ·) (fun hm => (u64_and_63_of_nat_eq hm).symm)
      hwf.1.2 hwf.2 huseL.1 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | sllzw d a b =>
    obtain ⟨d0', a', amt, rfl⟩ := checkCoreSpec_sllizw_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := shift_spec_aux (fun x y => (x <<< y) &&& mask32)
      (fun hm => (u64_and_31_of_nat_eq hm).symm) hwf.1.2 hwf.2 huseL.1 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | srl d a b =>
    obtain ⟨d0', a', amt, rfl⟩ := checkCoreSpec_srl_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := shift_spec_aux (· >>> ·) (fun hm => (u64_and_63_of_nat_eq hm).symm)
      hwf.1.2 hwf.2 huseL.1 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | srlzw d a b =>
    obtain ⟨d0', a', amt, rfl⟩ := checkCoreSpec_srlzw_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp; simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨rfl, hcond⟩
    have heq := shift_spec_aux (· >>> ·) (fun hm => (u64_and_63_of_31_eq hm).symm)
      hwf.1.2 hwf.2 huseL.1 hfr hcond
    exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
      (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
      rfl rfl rfl rfl rfl
  | select d cond a b =>
    obtain ⟨d0', x', rfl⟩ := checkCoreSpec_mov_inv hsp
    dsimp only [CoreOp.wf, CoreOp.forEachUse] at hwf huseL hsp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
    dsimp only [checkCoreSpec] at hsp
    cases hvc : vc.getD cond.toNat none with
    | none => rw [hvc] at hsp; simp at hsp
    | some cv =>
      rw [hvc] at hsp; dsimp only at hsp
      by_cases hcv : (cv != 0) = true
      · simp only [hcv, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsp
        rcases hsp with ⟨rfl, rfl, hma⟩
        have heq : (if AVM.frameGet s.frame cond != 0 then AVM.frameGet s.frame a
            else AVM.frameGet s.frame b) = AVM.frameGet s'A.frame (row.getD a.toNat 0) := by
          dsimp only [AVM.frameGet]
          simp only [hfr.vc_ok cond.toNat hwf.1.1.2 cv hvc, hcv, ↓reduceIte,
            (hfr.agree a.toNat hwf.1.2 huseL.1.2 hma).2]
        exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
          (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
          rfl rfl rfl rfl rfl
      · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
        simp only [hcvF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true'] at hsp
        rcases hsp with ⟨rfl, rfl, hmb⟩
        have heq : (if AVM.frameGet s.frame cond != 0 then AVM.frameGet s.frame a
            else AVM.frameGet s.frame b) = AVM.frameGet s'A.frame (row.getD b.toNat 0) := by
          dsimp only [AVM.frameGet]
          simp only [hfr.vc_ok cond.toNat hwf.1.1.2 cv hvc, hcvF,
            Bool.false_eq_true, ↓reduceIte,
            (hfr.agree b.toNat hwf.2 huseL.2 hmb).2]
        exact checkCoreSpec_set1_mk (by dsimp only [execCore]; rw [hs_pc, Nat.add_assoc])
          (by dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [← heq, hmem])
          rfl rfl rfl rfl rfl
  | beq a b tgt =>
    obtain ⟨f1, f1', m1, no, tk, h1, h2, h3, h4, h5⟩ :=
      checkCoreSpec_br_sim hs_pc hmem hfr hwf huseL hsp hfit htgt (Or.inl ⟨a, b, tgt, rfl⟩)
    exact ⟨f1, f1', m1, no, tk, h1, h2, h3, h4, Or.inl h5⟩
  | bne a b tgt =>
    obtain ⟨f1, f1', m1, no, tk, h1, h2, h3, h4, h5⟩ :=
      checkCoreSpec_br_sim hs_pc hmem hfr hwf huseL hsp hfit htgt (Or.inr ⟨a, b, tgt, rfl⟩)
    exact ⟨f1, f1', m1, no, tk, h1, h2, h3, h4, Or.inl h5⟩
  | _ => exact false_ne_true_absurd hsp

private theorem forEachUse_congr (fns : Array FnInfo) (fn : FnInfo) (ins : Instr)
    (hwf : ins.wf fns fn = true) (p q : Nat → Bool)
    (hpq : ∀ u, u < fn.numSlots.toNat → p u = q u) :
    forEachUse fns fn ins p = forEachUse fns fn ins q := by
  cases ins with
  | core c =>
    cases c <;> dsimp only [Instr.wf, CoreOp.wf, forEachUse, CoreOp.forEachUse] at hwf ⊢
    case bcall fnIdx argBase retBase =>
      cases hget : fns[fnIdx.toNat]? with
      | none => rfl
      | some callee =>
        rw [hget] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
        apply Bool.eq_iff_iff.mpr; simp only [rangeAll_iff]
        constructor
        · intro hh i hlo hhi; rw [← hpq i (by omega)]; exact hh i hlo hhi
        · intro hh i hlo hhi; rw [hpq i (by omega)]; exact hh i hlo hhi
    case bcallt tblIdx idxSlot argBase retBase arity retCount =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      rw [hpq _ hwf.1.1]
      congr 1
      apply Bool.eq_iff_iff.mpr; simp only [rangeAll_iff]
      constructor
      · intro hh i hlo hhi; rw [← hpq i (by omega)]; exact hh i hlo hhi
      · intro hh i hlo hhi; rw [hpq i (by omega)]; exact hh i hlo hhi
    case bcalli ptrSlot argBase retBase arity retCount =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      rw [hpq _ hwf.1.1]
      congr 1
      apply Bool.eq_iff_iff.mpr; simp only [rangeAll_iff]
      constructor
      · intro hh i hlo hhi; rw [← hpq i (by omega)]; exact hh i hlo hhi
      · intro hh i hlo hhi; rw [hpq i (by omega)]; exact hh i hlo hhi
    case bret resBase =>
      have hwf' := of_decide_eq_true hwf
      apply Bool.eq_iff_iff.mpr; simp only [rangeAll_iff]
      constructor
      · intro hh i hlo hhi; rw [← hpq i (by omega)]; exact hh i hlo hhi
      · intro hh i hlo hhi; rw [hpq i (by omega)]; exact hh i hlo hhi
    all_goals first
      | rfl
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
         repeat' (first | rw [hpq _ hwf] | rw [hpq _ hwf.1] | rw [hpq _ hwf.2] |
           rw [hpq _ hwf.1.1] | rw [hpq _ hwf.1.2] | rw [hpq _ hwf.1.1.1] |
           rw [hpq _ hwf.1.1.2] | rw [hpq _ hwf.1.1.1.2] | rw [hpq _ hwf.1.2.1])
         done)
  | opt o =>
    cases o <;> dsimp only [Instr.wf, OptOp.wf, forEachUse, OptOp.forEachUse] at hwf ⊢
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      repeat' (first | rw [hpq _ hwf.2] | rw [hpq _ hwf.1.2] |
        rw [hpq _ hwf.1.1.2] | rw [hpq _ hwf.1.1.1.2])
  | amode a =>
    cases a <;> dsimp only [Instr.wf, AmodeOp.wf, forEachUse, AmodeOp.forEachUse] at hwf ⊢
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      repeat' (first | rw [hpq _ hwf.1.1] | rw [hpq _ hwf.1.2] | rw [hpq _ hwf.2])
  | fbr f =>
    cases f <;> dsimp only [Instr.wf, FbrOp.wf, forEachUse, FbrOp.forEachUse] at hwf ⊢
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      repeat' (first | rw [hpq _ hwf.1] | rw [hpq _ hwf.1.1] | rw [hpq _ hwf.1.2])

private theorem remapSlots_tgt? (src : Slot → Slot) (d0 d1 argB retB resB : Slot) (ins : Instr) :
    (remapSlots src d0 d1 argB retB resB ins).tgt? = ins.tgt? := by
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem isJmp?_inv {ins : Instr} {tgt : UInt32} (h : isJmp? ins = some tgt) :
    ins = .core (.jmp tgt) := by
  cases ins with
  | core c => cases c <;> first | (cases h; rfl) | exact none_ne_some_absurd h
  | opt _ | amode _ | fbr _ => exact none_ne_some_absurd h

private theorem checkOptSpec_cmp_inv {vc : Slot → Option UInt64} {matOk : Slot → Bool}
    {src : Slot → Slot} {d0 : Slot} {o : OptOp} {ins' : Instr}
    (h : checkOptSpec vc matOk src d0 o ins' = true) :
    (∃ code d a b w, o = .cmp code d a b w) ∧
    (∃ code' d0' a' imm w', ins' = .opt (.cmpi code' d0' a' imm w')) := by
  refine ⟨?_, ?_⟩
  · cases o with
    | cmp code d a b w => exact ⟨code, d, a, b, w, rfl⟩
    | _ => exact false_ne_true_absurd h
  · cases o with
    | cmp code d a b w =>
      cases ins' with
      | opt o' => cases o' <;> first | exact ⟨_, _, _, _, _, rfl⟩ | exact false_ne_true_absurd h
      | core _ | amode _ | fbr _ => exact false_ne_true_absurd h
    | _ => exact false_ne_true_absurd h

public theorem step_spec_noncall_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {d0 d1 argB retB resB : Slot} {k n preSize entry newEntry : Nat}
    (hs_pc : s.pc = entry + k)
    (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hwf : ins.wf fns fn = true)
    (huseL : forEachUse fns fn ins (fun u => lrow.getD u false) = true)
    (hspec : checkSpecWithUses fns fn (fun sl => vc.getD sl.toNat none)
      (fun sl => !(df.getD sl.toNat false)) row d0 d1 argB retB resB ins ins' = true)
    (hnc : instrCallInfo? ins = none)
    (hnct : instrCallTableInfo? ins = none)
    (hnci : instrCallIndInfo? ins = none)
    (hnr : ∀ rb, ins ≠ .core (.bret rb))
    (hd0_eq : d0 = (instrDef0? ins').getD 0)
    (hfit : newEntry + preSize < 2 ^ 32)
    (htgt : ∀ tgt, ins'.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize) :
    let insR := remapInstr pcMap entry newEntry ins'
    (execIns fns ins s callTables sp roBase = .trap) ∨
    (∃ f1 f1' m1 nextOff taken,
      execIns fns ins s callTables sp roBase =
        .next { s with pc := entry + nextOff, frame := f1, mem := m1 } ∧
      execIns fns' insR s'A callTables sp roBase =
        .next { s'A with
          pc := if taken then newEntry + pcMap.getD nextOff 0 else s'A.pc + 1
          frame := f1', mem := m1 } ∧
      (taken = false → nextOff = k + 1 ∧ ins'.isTerminator = false) ∧
      (taken = true → ∃ tgt, ins.tgt? = some tgt ∧ nextOff = tgt.toNat - entry) ∧
      ((f1 = s.frame ∧ f1' = s'A.frame ∧
         instrDef0? ins = none ∧ instrDef1? ins = none ∧
         instrDef0? ins' = none ∧ instrDef1? ins' = none) ∨
       (∃ sd0 v, instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
         instrDef0? ins' = some d0 ∧ instrDef1? ins' = none ∧
         f1 = AVM.frameSet s.frame sd0 v ∧ f1' = AVM.frameSet s'A.frame d0 v) ∨
       (∃ sd0 sd1 v0 v1, instrDef0? ins = some sd0 ∧ instrDef1? ins = some sd1 ∧
         instrDef0? ins' = some d0 ∧ instrDef1? ins' = some d1 ∧ (sd0 ≠ sd1 → d0 ≠ d1) ∧
         f1 = AVM.frameSet (AVM.frameSet s.frame sd0 v0) sd1 v1 ∧
         f1' = AVM.frameSet (AVM.frameSet s'A.frame d0 v0) d1 v1))) := by
  intro insR
  unfold checkSpecWithUses at hspec
  dsimp only at hspec
  by_cases hrem :
      (ins' == remapSlots (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB ins) = true
  · simp only [hrem, ↓reduceIte] at hspec
    have hins'_eq : ins' = remapSlots (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB ins :=
      instr_eq_of_beq hrem
    subst hins'_eq
    simp only [Bool.and_eq_true] at hspec
    have huseM : forEachUse fns fn ins (fun u => !(df.getD u false)) = true := by
      have h1 := hspec.1
      have hwf_u : ∀ u, u < fn.numSlots.toNat → (UInt16.ofNat u).toNat = u := by
        intro u hu
        have hlt : u < 65536 := Nat.lt_trans hu (UInt16.toNat_lt_size fn.numSlots)
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      rw [← forEachUse_congr fns fn ins hwf (fun u => !(df.getD (UInt16.ofNat u).toNat false))
        (fun u => !(df.getD u false)) (fun u hu => by rw [hwf_u u hu])]
      exact h1
    have htgt_in : ∀ tgt, ins.tgt? = some tgt →
        entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize :=
      fun tgt ht => htgt tgt (by rw [remapSlots_tgt?]; exact ht)
    exact step_remap_noncall_sim (callTables := callTables) (sp := sp) (roBase := roBase)
      hs_pc hmem hfr hwf huseL huseM hspec.2 hnc hnct hnci hnr hd0_eq hfit htgt_in
  · have hremF :
        (ins' == remapSlots (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB ins) = false :=
      Bool.eq_false_iff.mpr hrem
    simp only [hremF, Bool.false_eq_true, ↓reduceIte] at hspec
    cases hev : evalConstInstr (fun sl => vc.getD sl.toNat none) ins with
    | some imm =>
      rw [hev] at hspec
      have hins'_eq : ins' = .core (.movi d0 imm) := instr_eq_of_beq hspec
      subst hins'_eq
      obtain ⟨sd0, hd0, hd1, _, _, _, _, _, hex⟩ :=
        evalConstInstr_sound (callTables := callTables) (sp := sp) (roBase := roBase)
          hwf hfr.vc_ok hev
      right
      refine ⟨AVM.frameSet s.frame sd0 imm, AVM.frameSet s'A.frame d0 imm, s.mem, k + 1, false,
        by rw [hex, hs_pc, Nat.add_assoc],
        by dsimp only [insR, remapInstr, CoreOp.remapTgt, execIns, execCore]; rw [hmem]; rfl,
        fun _ => ⟨rfl, rfl⟩, (fun h => by cases h),
        Or.inr (Or.inl ⟨sd0, imm, hd0, hd1, rfl, rfl, rfl, rfl⟩)⟩
    | none =>
      rw [hev] at hspec; dsimp only at hspec
      cases hjmp : isJmp? ins' with
      | some tgt' =>
        rw [hjmp] at hspec; dsimp only at hspec
        simp only [Bool.and_eq_true, beq_iff_eq] at hspec
        rcases hspec with ⟨hbr, htq⟩
        have hins'_eq : ins' = .core (.jmp tgt') := isJmp?_inv hjmp
        subst hins'_eq
        obtain ⟨tgt, htq2, _, hd0, hd1, _, _, _, _, _, hex⟩ :=
          constBranchDir_sound (callTables := callTables) (sp := sp) (roBase := roBase)
            hwf hfr.vc_ok hbr
        have htgt_eq : tgt = tgt' := Option.some.inj (htq2.symm.trans htq)
        subst htgt_eq
        obtain ⟨hlo, hhi, hpm⟩ := htgt tgt rfl
        right
        refine ⟨s.frame, s'A.frame, s.mem, tgt.toNat - entry, true,
          by rw [hex]; simp only [↓reduceIte, Nat.add_sub_cancel' hlo],
          by dsimp only [insR, remapInstr, CoreOp.remapTgt, execIns, execCore]
             rw [remapTgt_toNat hlo hhi hpm hfit, hmem]; rfl,
          (fun h => by cases h), fun _ => ⟨tgt, htq2, rfl⟩,
          Or.inl ⟨rfl, rfl, hd0, hd1, rfl, rfl⟩⟩
      | none =>
        rw [hjmp] at hspec; dsimp only at hspec
        cases ins with
        | core c =>
          obtain ⟨f1, f1', m1, nextOff, taken, h1, h2, hf, ht, hfr_c⟩ :=
            checkCoreSpec_sim (callTables := callTables) (sp := sp) (roBase := roBase)
              hs_pc hmem hfr hwf huseL hspec hfit htgt
          right
          refine ⟨f1, f1', m1, nextOff, taken, h1, h2, hf, ht, ?_⟩
          rcases hfr_c with h0 | h1'
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1')
        | opt o =>
          obtain ⟨⟨code, d, a, b, w, rfl⟩, ⟨code', d0', a', imm, w', rfl⟩⟩ :=
            checkOptSpec_cmp_inv hspec
          dsimp only [Instr.wf, OptOp.wf, forEachUse, OptOp.forEachUse] at hwf huseL
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf huseL
          dsimp only [checkOptSpec] at hspec
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            Bool.not_eq_true'] at hspec
          rcases hspec with ⟨⟨rfl, hwEq⟩, hcond⟩
          subst w'
          have heq : evalCmp code w.shift (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) =
              evalCmp code' w.shift (AVM.frameGet s'A.frame a') imm := by
            rcases hcond with ⟨⟨⟨rfl, hvb⟩, rfl⟩, hma⟩ | ⟨⟨⟨rfl, hva⟩, rfl⟩, hmb⟩
            · dsimp only [AVM.frameGet]
              rw [hfr.vc_ok b.toNat hwf.1.2 imm hvb,
                (hfr.agree a.toNat hwf.1.1.2 huseL.1 hma).2]
            · dsimp only [AVM.frameGet]
              rw [hfr.vc_ok a.toNat hwf.1.1.2 imm hva,
                (hfr.agree b.toNat hwf.1.2 huseL.2 hmb).2, evalCmp_swap]
          right
          refine ⟨_, _, s.mem, k + 1, false,
            by dsimp only [execIns, execOpt]; rw [hs_pc, Nat.add_assoc],
            by dsimp only [insR, remapInstr, execIns, execOpt]; rw [← heq, hmem]; rfl,
            fun _ => ⟨rfl, rfl⟩, (fun h => by cases h),
            Or.inr (Or.inl ⟨d, _, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
        | amode _ | fbr _ => exact false_ne_true_absurd hspec

/-! ## 3. Direct `#[]`-Aware Certificate Transfer (`nextOutVCFast`, `nextOutPhysFast`, Edges) -/

private theorem isIncjlt?_none_of_def0_none {ins : Instr} (h : instrDef0? ins = none) :
    isIncjlt? ins = none := by
  cases ins with
  | fbr f => cases f <;> first | rfl | cases h
  | core _ | opt _ | amode _ => rfl

private theorem isIncjlt?_eq_def0 {ins : Instr} {i sd0 : Slot}
    (hinc : isIncjlt? ins = some i) (hd0 : instrDef0? ins = some sd0) : i = sd0 := by
  cases ins with
  | fbr f => cases f <;> first | (cases hinc; exact Option.some.inj hd0) | cases hinc
  | core _ | opt _ | amode _ => cases hinc

private theorem isIncjlt?_none_of_def1_some {ins : Instr} {sd1 : Slot}
    (hd1 : instrDef1? ins = some sd1) : isIncjlt? ins = none := by
  cases ins with
  | fbr f => cases f <;> cases hd1
  | core _ | opt _ | amode _ => rfl

public theorem nextOutVCFast_ok {fns : Array FnInfo} {fn : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {vc : Array (Option UInt64)} {s : AVM.State} {ins : Instr} {f1 : List UInt64}
    (hwf : ins.wf fns fn = true)
    (hflen : s.frame.length = fn.numSlots.toNat)
    (hsz : vc.isEmpty = true ∨ vc.size = fn.numSlots.toNat)
    (hvc : ∀ v, v < fn.numSlots.toNat → ∀ c, vc.getD v none = some c → s.frame.getD v 0 = c)
    (hnc : instrCallInfo? ins = none)
    (hnct : instrCallTableInfo? ins = none)
    (hnci : instrCallIndInfo? ins = none)
    (hf1 :
      (f1 = s.frame ∧ instrDef0? ins = none ∧ instrDef1? ins = none) ∨
      (∃ sd0 val, instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
        f1 = AVM.frameSet s.frame sd0 val ∧
        execIns fns ins s callTables sp roBase = .next { s with pc := s.pc + 1, frame := f1 }) ∨
      (∃ sd0 val, isIncjlt? ins = some sd0 ∧ instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
        f1 = AVM.frameSet s.frame sd0 val) ∨
      (∃ sd0 sd1 v0 v1, instrDef0? ins = some sd0 ∧ instrDef1? ins = some sd1 ∧
        f1 = AVM.frameSet (AVM.frameSet s.frame sd0 v0) sd1 v1)) :
    ∀ v, v < fn.numSlots.toNat → ∀ c,
      (nextOutVCFast fns fn.numSlots.toNat vc ins).getD v none = some c → f1.getD v 0 = c := by
  intro v hv c hc
  unfold nextOutVCFast at hc
  rcases hf1 with ⟨rfl, hd0, hd1⟩ | ⟨sd0, val, hd0, hd1, rfl, hex⟩ |
      ⟨sd0, val, hinc, hd0, hd1, rfl⟩ | ⟨sd0, sd1, v0, v1, hd0, hd1, rfl⟩
  · have hni : isIncjlt? ins = none := isIncjlt?_none_of_def0_none hd0
    rw [hni, hnc, hnct, hnci, hd1, hd0] at hc
    exact hvc v hv c hc
  · cases hinc0 : isIncjlt? ins with
    | some i =>
      have hi_eq : i = sd0 := isIncjlt?_eq_def0 hinc0 hd0
      subst hi_eq
      rw [hinc0] at hc; dsimp only at hc
      split at hc
      · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc; cases hc
      · next hne =>
        have hvcsz : vc.size = fn.numSlots.toNat := hsz.resolve_left hne
        by_cases hvi : v = i.toNat
        · subst hvi; rw [array_getD_setIfInBounds_self vc i.toNat none none (hvcsz ▸ hv)] at hc
          cases hc
        · rw [array_getD_setIfInBounds_ne vc i.toNat v none none (Ne.symm hvi)] at hc
          dsimp only [AVM.frameSet]; rw [list_getD_set_ne s.frame val 0 (Ne.symm hvi)]
          exact hvc v hv c hc
    | none =>
      rw [hinc0, hnc, hnct, hnci, hd1, hd0] at hc; dsimp only at hc
      cases hev : evalConstInstr (fun sl => vc.getD sl.toNat none) ins with
      | some ev =>
        rw [hev] at hc; dsimp only at hc
        obtain ⟨sd0', hd0', _, _, _, _, _, _, hex'⟩ :=
          evalConstInstr_sound (callTables := callTables) (sp := sp) (roBase := roBase)
            hwf hvc hev
        have hsd_eq : sd0' = sd0 := Option.some.inj (hd0'.symm.trans hd0)
        subst sd0'
        have hst_eq : AVM.frameSet s.frame sd0 val = AVM.frameSet s.frame sd0 ev := by
          have h1 := hex.symm.trans hex'
          exact congrArg AVM.State.frame (AVM.StepResult.next.inj h1)
        by_cases hvs : v = sd0.toNat
        · subst hvs
          rw [array_getD_setIfInBounds_self _ sd0.toNat (some ev) none
            (by rw [ensureOpt_size]; exact hv)] at hc
          have hceq : ev = c := Option.some.inj hc
          subst hceq
          rw [hst_eq]; exact list_getD_set_self s.frame ev 0 (hflen ▸ hv)
        · rw [array_getD_setIfInBounds_ne _ sd0.toNat v (some ev) none (Ne.symm hvs),
            ensureOpt_getD fn.numSlots.toNat vc v hsz] at hc
          dsimp only [AVM.frameSet]; rw [list_getD_set_ne s.frame val 0 (Ne.symm hvs)]
          exact hvc v hv c hc
      | none =>
        rw [hev] at hc; dsimp only at hc
        split at hc
        · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc; cases hc
        · next hne =>
          have hvcsz : vc.size = fn.numSlots.toNat := hsz.resolve_left hne
          by_cases hvs : v = sd0.toNat
          · subst hvs
            rw [array_getD_setIfInBounds_self vc sd0.toNat none none (hvcsz ▸ hv)] at hc; cases hc
          · rw [array_getD_setIfInBounds_ne vc sd0.toNat v none none (Ne.symm hvs)] at hc
            dsimp only [AVM.frameSet]; rw [list_getD_set_ne s.frame val 0 (Ne.symm hvs)]
            exact hvc v hv c hc
  · rw [hinc] at hc; dsimp only at hc
    split at hc
    · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc; cases hc
    · next hne =>
      have hvcsz : vc.size = fn.numSlots.toNat := hsz.resolve_left hne
      by_cases hvs : v = sd0.toNat
      · subst hvs
        rw [array_getD_setIfInBounds_self vc sd0.toNat none none (hvcsz ▸ hv)] at hc; cases hc
      · rw [array_getD_setIfInBounds_ne vc sd0.toNat v none none (Ne.symm hvs)] at hc
        dsimp only [AVM.frameSet]; rw [list_getD_set_ne s.frame val 0 (Ne.symm hvs)]
        exact hvc v hv c hc
  · have hni : isIncjlt? ins = none := isIncjlt?_none_of_def1_some hd1
    rw [hni, hnc, hnct, hnci, hd1, hd0] at hc; dsimp only at hc
    split at hc
    · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc; cases hc
    · next hne =>
      have hvcsz : vc.size = fn.numSlots.toNat := hsz.resolve_left hne
      by_cases hv1 : v = sd1.toNat
      · subst hv1
        rw [array_getD_setIfInBounds_self _ sd1.toNat none none (by simp [hvcsz, hv])] at hc
        cases hc
      · rw [array_getD_setIfInBounds_ne _ sd1.toNat v none none (Ne.symm hv1)] at hc
        by_cases hv0 : v = sd0.toNat
        · subst hv0
          rw [array_getD_setIfInBounds_self vc sd0.toNat none none (hvcsz ▸ hv)] at hc; cases hc
        · rw [array_getD_setIfInBounds_ne vc sd0.toNat v none none (Ne.symm hv0)] at hc
          dsimp only [AVM.frameSet]
          rw [list_getD_set_ne _ v1 0 (Ne.symm hv1), list_getD_set_ne s.frame v0 0 (Ne.symm hv0)]
          exact hvc v hv c hc

private theorem isMovI?_inv {ins : Instr} {d0 : Slot} {imm : UInt64}
    (h : isMovI? ins = some (d0, imm)) : ins = .core (.movi d0 imm) := by
  cases ins with
  | core c => cases c <;> first | (cases h; rfl) | exact none_ne_some_absurd h
  | opt _ | amode _ | fbr _ => exact none_ne_some_absurd h

private theorem isCopyInstr_inv {ins : Instr} {d a : Slot}
    (h : isCopyInstr ins = some (d, a)) : ins = .core (.mov d a) := by
  cases ins with
  | core c => cases c <;> first | (cases h; rfl) | exact none_ne_some_absurd h
  | opt _ | amode _ | fbr _ => exact none_ne_some_absurd h

public theorem nextOutPhysFast_ok {fns : Array FnInfo} {fn' : FnInfo}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {f' f1' : List UInt64} {ins' : Instr}
    (hwf' : ins'.wf fns fn' = true)
    (hf'len : f'.length = fn'.numSlots.toNat)
    (hpc_sz : pc.isEmpty = true ∨ pc.size = fn'.numSlots.toNat)
    (hpe_sz : pe.isEmpty = true ∨ pe.size = fn'.numSlots.toNat)
    (hpc_ok : ∀ p, p < fn'.numSlots.toNat → ∀ c, pc.getD p none = some c → f'.getD p 0 = c)
    (hpe_ok : ∀ p, p < fn'.numSlots.toNat → ∀ q, pe.getD p none = some q →
      q.toNat < fn'.numSlots.toNat ∧ f'.getD p 0 = f'.getD q.toNat 0)
    (hnc' : instrCallInfo? ins' = none)
    (hnct' : instrCallTableInfo? ins' = none)
    (hnci' : instrCallIndInfo? ins' = none)
    (hf1' :
      (f1' = f' ∧ instrDef0? ins' = none ∧ instrDef1? ins' = none) ∨
      (∃ d0 val, instrDef0? ins' = some d0 ∧ instrDef1? ins' = none ∧
        f1' = AVM.frameSet f' d0 val ∧
        (∀ d imm, ins' = .core (.movi d imm) → d = d0 ∧ val = imm) ∧
        (∀ d a, ins' = .core (.mov d a) → d = d0 ∧ val = AVM.frameGet f' a)) ∨
      (∃ d0 d1 v0 v1, instrDef0? ins' = some d0 ∧ instrDef1? ins' = some d1 ∧
        f1' = AVM.frameSet (AVM.frameSet f' d0 v0) d1 v1)) :
    let res := nextOutPhysFast fns fn'.numSlots.toNat pc pe ins'
    (∀ p, p < fn'.numSlots.toNat → ∀ c, res.1.getD p none = some c → f1'.getD p 0 = c) ∧
    (∀ p, p < fn'.numSlots.toNat → ∀ q, res.2.getD p none = some q →
      q.toNat < fn'.numSlots.toNat ∧ f1'.getD p 0 = f1'.getD q.toNat 0) := by
  intro res
  dsimp only [res, nextOutPhysFast]
  cases hmi : isMovI? ins' with
  | some pair =>
    rcases pair with ⟨d0, imm⟩
    have hins' : ins' = .core (.movi d0 imm) := isMovI?_inv hmi
    subst hins'
    rcases hf1' with ⟨_, hd0, _⟩ | ⟨d0', val, hd0, _, rfl, hmovi, _⟩ | ⟨_, _, _, _, _, hd1, _⟩
    · cases hd0
    · obtain ⟨hd_eq, hv_eq⟩ := hmovi d0 imm rfl
      subst d0'; subst val
      have hd_lt : d0.toNat < fn'.numSlots.toNat := of_decide_eq_true hwf'
      constructor
      · intro p hp c hc
        dsimp only at hc
        by_cases hpd : p = d0.toNat
        · subst hpd
          rw [array_getD_setIfInBounds_self _ d0.toNat (some imm) none
            (by rw [ensureOpt_size]; exact hd_lt)] at hc
          have hceq : imm = c := Option.some.inj hc
          subst hceq; exact list_getD_set_self f' imm 0 (hf'len ▸ hd_lt)
        · rw [array_getD_setIfInBounds_ne _ d0.toNat p (some imm) none (Ne.symm hpd),
            ensureOpt_getD fn'.numSlots.toNat pc p hpc_sz] at hc
          dsimp only [AVM.frameSet]; rw [list_getD_set_ne f' imm 0 (Ne.symm hpd)]
          exact hpc_ok p hp c hc
      · intro p hp q hq
        dsimp only at hq
        split at hq
        · next hsame =>
          have h0 := hpc_ok d0.toNat hd_lt imm (beq_iff_eq.mp hsame)
          have hfeq : ∀ u, (AVM.frameSet f' d0 imm).getD u 0 = f'.getD u 0 := fun u => by
            dsimp only [AVM.frameSet]
            by_cases hud : u = d0.toNat
            · subst hud; rw [list_getD_set_self f' imm 0 (hf'len ▸ hd_lt), h0]
            · exact list_getD_set_ne f' imm 0 (Ne.symm hud)
          obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq
          exact ⟨hqlt, by rw [hfeq p, hfeq q.toNat, heq]⟩
        · obtain ⟨hpd, hqd, hq0⟩ := peKill_get d0 pe hq
          obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq0
          have hqdN : q.toNat ≠ d0.toNat :=
            fun heqN => hqd (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqN))
          refine ⟨hqlt, ?_⟩
          dsimp only [AVM.frameSet]
          rw [list_getD_set_ne f' imm 0 (Ne.symm hpd), list_getD_set_ne f' imm 0 (Ne.symm hqdN)]
          exact heq
    · cases hd1
  | none =>
    cases hcp : isCopyInstr ins' with
    | some pair =>
      rcases pair with ⟨d0, a'⟩
      have hins' : ins' = .core (.mov d0 a') := isCopyInstr_inv hcp
      subst hins'
      rcases hf1' with ⟨_, hd0, _⟩ | ⟨d0', val, hd0, _, rfl, _, hmov⟩ | ⟨_, _, _, _, _, hd1, _⟩
      · cases hd0
      · obtain ⟨hd_eq, hv_eq⟩ := hmov d0 a' rfl
        subst d0'; subst val
        dsimp only [Instr.wf, CoreOp.wf] at hwf'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
        let root := (pe.getD a'.toNat none).getD a'
        have hroot_lt : root.toNat < fn'.numSlots.toNat := by
          dsimp only [root]
          cases hpeA : pe.getD a'.toNat none with
          | none => exact hwf'.2
          | some r => exact (hpe_ok a'.toNat hwf'.2 r hpeA).1
        have hroot_eq : f'.getD a'.toNat 0 = f'.getD root.toNat 0 := by
          dsimp only [root]
          cases hpeA : pe.getD a'.toNat none with
          | none => rfl
          | some r => exact (hpe_ok a'.toNat hwf'.2 r hpeA).2
        have hmov_val : ∀ c,
            (match pc.getD a'.toNat none with
             | some c => some c
             | none => match pc.getD root.toNat none with
               | some c => some c
               | none => if d0 == root then pc.getD d0.toNat none else none) = some c →
            AVM.frameGet f' a' = c := by
          intro c hc
          cases h1 : pc.getD a'.toNat none with
          | some c1 =>
            rw [h1] at hc; cases hc; exact hpc_ok a'.toNat hwf'.2 c h1
          | none =>
            rw [h1] at hc; dsimp only at hc
            cases h2 : pc.getD root.toNat none with
            | some c2 =>
              rw [h2] at hc; cases hc
              exact hroot_eq.trans (hpc_ok root.toNat hroot_lt c h2)
            | none =>
              rw [h2] at hc; dsimp only at hc
              split at hc
              · next heq =>
                have hdr : d0 = root := beq_iff_eq.mp heq
                subst hdr; rw [h2] at hc; cases hc
              · cases hc
        constructor
        · intro p hp c hc
          dsimp only at hc
          let c? := match pc.getD a'.toNat none with
            | some c => some c
            | none => match pc.getD root.toNat none with
              | some c => some c
              | none => if d0 == root then pc.getD d0.toNat none else none
          change (match c? with
            | some c => (ensureOpt fn'.numSlots.toNat pc).setIfInBounds d0.toNat (some c)
            | none => if pc.isEmpty then pc else pc.setIfInBounds d0.toNat none).getD p none =
              some c at hc
          cases hc? : c? with
          | some c0 =>
            rw [hc?] at hc; dsimp only at hc
            by_cases hpd : p = d0.toNat
            · subst hpd
              rw [array_getD_setIfInBounds_self _ d0.toNat (some c0) none
                (by rw [ensureOpt_size]; exact hwf'.1)] at hc
              have hceq : c0 = c := Option.some.inj hc
              subst hceq
              dsimp only [AVM.frameSet]
              rw [list_getD_set_self f' (AVM.frameGet f' a') 0 (hf'len ▸ hwf'.1)]
              exact hmov_val c0 hc?
            · rw [array_getD_setIfInBounds_ne _ d0.toNat p (some c0) none (Ne.symm hpd),
                ensureOpt_getD fn'.numSlots.toNat pc p hpc_sz] at hc
              dsimp only [AVM.frameSet]
              rw [list_getD_set_ne f' (AVM.frameGet f' a') 0 (Ne.symm hpd)]
              exact hpc_ok p hp c hc
          | none =>
            rw [hc?] at hc; dsimp only at hc
            split at hc
            · next hem => rw [array_getD_of_isEmpty pc none p hem] at hc; cases hc
            · next hne =>
              have hpcsz : pc.size = fn'.numSlots.toNat := hpc_sz.resolve_left hne
              by_cases hpd : p = d0.toNat
              · subst hpd
                rw [array_getD_setIfInBounds_self pc d0.toNat none none (hpcsz ▸ hwf'.1)] at hc
                cases hc
              · rw [array_getD_setIfInBounds_ne pc d0.toNat p none none (Ne.symm hpd)] at hc
                dsimp only [AVM.frameSet]
                rw [list_getD_set_ne f' (AVM.frameGet f' a') 0 (Ne.symm hpd)]
                exact hpc_ok p hp c hc
        · intro p hp q hq
          dsimp only at hq
          split at hq
          · next hsame =>
            have hdr : d0 = root := beq_iff_eq.mp hsame
            have hfeq : ∀ u, (AVM.frameSet f' d0 (AVM.frameGet f' a')).getD u 0 = f'.getD u 0 := by
              intro u; dsimp only [AVM.frameSet]
              by_cases hud : u = d0.toNat
              · subst hud
                rw [list_getD_set_self f' (AVM.frameGet f' a') 0 (hf'len ▸ hwf'.1)]
                dsimp only [AVM.frameGet]; rw [hroot_eq, hdr]
              · exact list_getD_set_ne f' (AVM.frameGet f' a') 0 (Ne.symm hud)
            obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq
            exact ⟨hqlt, by rw [hfeq p, hfeq q.toNat, heq]⟩
          · next hdiff =>
            have hdne : d0 ≠ root := fun heq => hdiff (beq_iff_eq.mpr heq)
            have hrne : d0.toNat ≠ root.toNat :=
              fun heq => hdne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
            by_cases hpd : p = d0.toNat
            · subst hpd
              rw [array_getD_setIfInBounds_self _ d0.toNat (some root) none
                (by rw [ensureOpt_size]; exact hwf'.1)] at hq
              have hreq : root = q := Option.some.inj hq
              subst hreq
              refine ⟨hroot_lt, ?_⟩
              dsimp only [AVM.frameSet]
              rw [list_getD_set_self f' (AVM.frameGet f' a') 0 (hf'len ▸ hwf'.1),
                list_getD_set_ne f' (AVM.frameGet f' a') 0 hrne]
              exact hroot_eq
            · rw [array_getD_setIfInBounds_ne _ d0.toNat p (some root) none (Ne.symm hpd),
                ensureOpt_getD fn'.numSlots.toNat (peKill d0 pe) p
                  (peKill_isEmpty_or_size d0 pe fn'.numSlots.toNat hpe_sz)] at hq
              obtain ⟨_, hqd, hq0⟩ := peKill_get d0 pe hq
              obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq0
              have hqdN : q.toNat ≠ d0.toNat :=
                fun heqN => hqd (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqN))
              refine ⟨hqlt, ?_⟩
              dsimp only [AVM.frameSet]
              rw [list_getD_set_ne f' (AVM.frameGet f' a') 0 (Ne.symm hpd),
                list_getD_set_ne f' (AVM.frameGet f' a') 0 (Ne.symm hqdN)]
              exact heq
      · cases hd1
    | none =>
      rw [hnc', hnct', hnci']
      rcases hf1' with ⟨rfl, hd0, hd1⟩ | ⟨d0, val, hd0, hd1, rfl, _, _⟩ |
          ⟨d0, d1, v0, v1, hd0, hd1, rfl⟩
      · rw [hd1, hd0]; exact ⟨hpc_ok, hpe_ok⟩
      · rw [hd1, hd0]; dsimp only
        constructor
        · intro p hp c hc
          split at hc
          · next hem => rw [array_getD_of_isEmpty pc none p hem] at hc; cases hc
          · next hne =>
            have hpcsz : pc.size = fn'.numSlots.toNat := hpc_sz.resolve_left hne
            by_cases hpd : p = d0.toNat
            · subst hpd
              rw [array_getD_setIfInBounds_self pc d0.toNat none none (hpcsz ▸ hp)] at hc; cases hc
            · rw [array_getD_setIfInBounds_ne pc d0.toNat p none none (Ne.symm hpd)] at hc
              dsimp only [AVM.frameSet]; rw [list_getD_set_ne f' val 0 (Ne.symm hpd)]
              exact hpc_ok p hp c hc
        · intro p hp q hq
          obtain ⟨hpd, hqd, hq0⟩ := peKill_get d0 pe hq
          obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq0
          have hqdN : q.toNat ≠ d0.toNat :=
            fun heqN => hqd (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqN))
          refine ⟨hqlt, ?_⟩
          dsimp only [AVM.frameSet]
          rw [list_getD_set_ne f' val 0 (Ne.symm hpd), list_getD_set_ne f' val 0 (Ne.symm hqdN)]
          exact heq
      · rw [hd1, hd0]; dsimp only
        constructor
        · intro p hp c hc
          split at hc
          · next hem => rw [array_getD_of_isEmpty pc none p hem] at hc; cases hc
          · next hne =>
            have hpcsz : pc.size = fn'.numSlots.toNat := hpc_sz.resolve_left hne
            by_cases hp1 : p = d1.toNat
            · subst hp1
              rw [array_getD_setIfInBounds_self _ d1.toNat none none (by simp [hpcsz, hp])] at hc
              cases hc
            · rw [array_getD_setIfInBounds_ne _ d1.toNat p none none (Ne.symm hp1)] at hc
              by_cases hp0 : p = d0.toNat
              · subst hp0
                rw [array_getD_setIfInBounds_self pc d0.toNat none none (hpcsz ▸ hp)] at hc
                cases hc
              · rw [array_getD_setIfInBounds_ne pc d0.toNat p none none (Ne.symm hp0)] at hc
                dsimp only [AVM.frameSet]
                rw [list_getD_set_ne _ v1 0 (Ne.symm hp1), list_getD_set_ne f' v0 0 (Ne.symm hp0)]
                exact hpc_ok p hp c hc
        · intro p hp q hq
          split at hq
          · next hem => rw [array_getD_of_isEmpty pe none p hem] at hq; cases hq
          · obtain ⟨hp1, hq1, hq'⟩ := peKill_get d1 (peKill d0 pe) hq
            obtain ⟨hp0, hq0, hq00⟩ := peKill_get d0 pe hq'
            obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq00
            have hq1N : q.toNat ≠ d1.toNat :=
              fun heqN => hq1 (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqN))
            have hq0N : q.toNat ≠ d0.toNat :=
              fun heqN => hq0 (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqN))
            refine ⟨hqlt, ?_⟩
            dsimp only [AVM.frameSet]
            rw [list_getD_set_ne _ v1 0 (Ne.symm hp1), list_getD_set_ne f' v0 0 (Ne.symm hp0),
              list_getD_set_ne _ v1 0 (Ne.symm hq1N), list_getD_set_ne f' v0 0 (Ne.symm hq0N)]
            exact heq

/-- Construct `CertFrameRel` at successor offset `s` from `checkSuccEdgeFast ... s = true`
(covering skipped step, folded branch, and kept 0/1/2-def instructions). -/
public theorem edge_cert_transfer {fns : Array FnInfo} {fn fn' : FnInfo}
    {slice pre : Array Instr} {liveIn : Array (Array Bool)} {cmap : Array (Array Slot)}
    {pcMap : Array Nat} {cert : CopyPropCert}
    {ins : Instr} {row : Array Slot} {dfPre : Array Bool}
    {outVC outPC : Array (Option UInt64)} {outPE : Array (Option Slot)}
    {f f' f1 f1' : List UInt64} {skipped isFoldBr : Bool} {d0 d1 retB : Slot} {k s : Nat}
    (halloc : checkFnSlotAlloc fns fn fn'.numSlots slice liveIn cmap pre pcMap = true)
    (hlive : checkFnLive fns fn slice liveIn = true)
    (hcert : checkCopyPropCertFast fns fn fn' slice pre liveIn cmap pcMap cert = true)
    (hs : s < slice.size)
    (hlback : ∀ v, v < fn.numSlots.toNat → (liveIn.getD s #[]).getD v false = true →
      isDefSlot fns ins v = false → (liveIn.getD k #[]).getD v false = true)
    (hfrPre : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat
      (liveIn.getD k #[]) row (cert.vConst.getD k #[]) dfPre
      (cert.pConst.getD k #[]) (cert.pEq.getD k #[]) f f' ∨
      (f.length = fn.numSlots.toNat ∧ f'.length = fn'.numSlots.toNat ∧
        ∀ v, v < fn.numSlots.toNat → (liveIn.getD k #[]).getD v false = true →
          dfPre.getD v false = false →
          (row.getD v 0).toNat < fn'.numSlots.toNat ∧ f.getD v 0 = f'.getD (row.getD v 0).toNat 0))
    (hf1_len : f1.length = fn.numSlots.toNat)
    (hf1'_len : f1'.length = fn'.numSlots.toNat)
    (houtVC : ∀ v, v < fn.numSlots.toNat → ∀ c, outVC.getD v none = some c → f1.getD v 0 = c)
    (houtPC : ∀ p, p < fn'.numSlots.toNat → ∀ c, outPC.getD p none = some c → f1'.getD p 0 = c)
    (houtPE : ∀ p, p < fn'.numSlots.toNat → ∀ q, outPE.getD p none = some q →
      q.toNat < fn'.numSlots.toNat ∧ f1'.getD p 0 = f1'.getD q.toNat 0)
    (hedge : checkSuccEdgeFast fns fn.numSlots.toNat fn'.numSlots.toNat
      (buildLiveListAux (liveIn.getD s #[]) 0 fn.numSlots.toNat #[]) cmap cert ins row dfPre
      outVC outPC outPE skipped isFoldBr d0 d1 retB s = true)
    (hnc : instrCallInfo? ins = none)
    (hnct : instrCallTableInfo? ins = none)
    (hnci : instrCallIndInfo? ins = none)
    (hstep :
      (skipped = true ∧ f1' = f' ∧
        ((f1 = f ∧ isCopyInstr ins = none ∧ instrDef0? ins = none) ∨
         (∃ d a, isCopyInstr ins = some (d, a) ∧ instrDef0? ins = some d ∧
           a.toNat < fn.numSlots.toNat ∧ (liveIn.getD k #[]).getD a.toNat false = true ∧
           f1 = AVM.frameSet f d (AVM.frameGet f a)) ∨
         (∃ sd0 v, isCopyInstr ins = none ∧ instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
           f1 = AVM.frameSet f sd0 v))) ∨
      (skipped = false ∧ isFoldBr = true ∧ f1 = f ∧ f1' = f' ∧
        instrDef0? ins = none ∧ instrDef1? ins = none) ∨
      (skipped = false ∧ isFoldBr = false ∧
        ((f1 = f ∧ f1' = f' ∧ instrDef0? ins = none ∧ instrDef1? ins = none) ∨
         (∃ sd0 v, instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
           f1 = AVM.frameSet f sd0 v ∧ f1' = AVM.frameSet f' d0 v) ∨
         (∃ sd0 sd1 v0 v1, instrDef0? ins = some sd0 ∧ instrDef1? ins = some sd1 ∧
           (sd0 ≠ sd1 → d0 ≠ d1) ∧
           f1 = AVM.frameSet (AVM.frameSet f sd0 v0) sd1 v1 ∧
           f1' = AVM.frameSet (AVM.frameSet f' d0 v0) d1 v1)))) :
    cert.reach.getD s false = true ∧
    CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat
      (liveIn.getD s #[]) (cmap.getD s #[])
      (cert.vConst.getD s #[]) (cert.defd.getD s #[])
      (cert.pConst.getD s #[]) (cert.pEq.getD s #[]) f1 f1' := by
  have hagree_pre : ∀ v, v < fn.numSlots.toNat → (liveIn.getD k #[]).getD v false = true →
      dfPre.getD v false = false →
      (row.getD v 0).toNat < fn'.numSlots.toNat ∧ f.getD v 0 = f'.getD (row.getD v 0).toNat 0 := by
    rcases hfrPre with h1 | h2
    · exact h1.agree
    · exact h2.2.2
  have hflen : f.length = fn.numSlots.toNat := by
    rcases hfrPre with h1 | h2; exact h1.f_len; exact h2.1
  have hf'len : f'.length = fn'.numSlots.toNat := by
    rcases hfrPre with h1 | h2; exact h1.f'_len; exact h2.2.1
  unfold checkSuccEdgeFast at hedge
  simp only [Bool.and_eq_true] at hedge
  rcases hedge with ⟨⟨⟨⟨hreachS, hsubVC⟩, hsubPC⟩, hsubPE⟩, hfrm⟩
  -- Extract row sizes and `df_wf`/`pe_lt` at `s` from the validators.
  have hliveS_sz : (liveIn.getD s #[]).size = fn.numSlots.toNat := by
    unfold checkFnLive at hlive
    simp only [Bool.and_eq_true, beq_iff_eq] at hlive
    have hi := (allBelow_iff slice.size _).mp hlive.2 s hs
    unfold checkInstLive at hi; simp only [Bool.and_eq_true, beq_iff_eq] at hi
    exact hi.1.1
  obtain ⟨_, _, _, _, _, _, _, hcmAll, _, _, _⟩ := checkFnSlotAlloc_props halloc
  obtain ⟨_, hrowS_sz, hrowS_lt⟩ := hcmAll s hs
  unfold checkCopyPropCertFast at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  have hstepS := checkAllStepsFast_spec fns fn fn' slice pre liveIn _ cmap pcMap cert 0 slice.size
    hcert.2 s (Nat.zero_le _) hs hreachS
  unfold checkCertStepFast at hstepS
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hstepS
  rcases hstepS with ⟨⟨⟨⟨⟨⟨hvcS_sz, hdfS_sz⟩, hpcS_sz⟩, hpeS_sz⟩, hdfS_wf⟩, hpeS_lt⟩, _⟩
  have hvcS_ok : ∀ v, v < fn.numSlots.toNat → ∀ c,
      (cert.vConst.getD s #[]).getD v none = some c → f1.getD v 0 = c :=
    fun v hv c hc => houtVC v hv c (optSub_spec hsubVC v hv c hc)
  have hpcS_ok : ∀ p, p < fn'.numSlots.toNat → ∀ c,
      (cert.pConst.getD s #[]).getD p none = some c → f1'.getD p 0 = c :=
    fun p hp c hc => houtPC p hp c (optSub_spec hsubPC p hp c hc)
  have hpeS_ok : ∀ p, p < fn'.numSlots.toNat → ∀ q,
      (cert.pEq.getD s #[]).getD p none = some q → f1'.getD p 0 = f1'.getD q.toNat 0 :=
    fun p hp q hq => (houtPE p hp q (optSub_spec hsubPE p hp q hq)).2
  have hdfS_wf' : ∀ v, v < fn.numSlots.toNat → (cert.defd.getD s #[]).getD v false = true →
      (liveIn.getD s #[]).getD v false = true ∧
      ((cert.vConst.getD s #[]).getD v none).isSome = true := by
    intro v hv hdf
    rcases hdfS_wf with hem | hchk
    · rw [array_getD_of_isEmpty _ false v hem] at hdf; cases hdf
    · exact checkDefdAux_spec _ _ _ 0 fn.numSlots.toNat hchk v (Nat.zero_le _) hv hdf
  have hpeS_lt' : ∀ p, p < fn'.numSlots.toNat → ∀ q,
      (cert.pEq.getD s #[]).getD p none = some q → q.toNat < fn'.numSlots.toNat := by
    intro p hp q hq
    rcases hpeS_lt with hem | hchk
    · rw [array_getD_of_isEmpty _ none p hem] at hq; cases hq
    · exact checkPeBoundsAux_spec _ 0 fn'.numSlots.toNat hchk p (Nat.zero_le _) hp q hq
  refine ⟨hreachS, ⟨hf1_len, hf1'_len, hliveS_sz, hrowS_sz, hvcS_sz, hdfS_sz, hpcS_sz, hpeS_sz,
    hdfS_wf', hpeS_lt', hvcS_ok, ?_, hpcS_ok, hpeS_ok⟩⟩
  intro v hv hlS hndS
  have hcv'_lt : ((cmap.getD s #[]).getD v 0).toNat < fn'.numSlots.toNat := hrowS_lt v hv hlS
  refine ⟨hcv'_lt, ?_⟩
  obtain ⟨idxL, hidxL, hvEq⟩ := buildLiveListAux_mem (liveIn.getD s #[]) fn.numSlots.toNat hv hlS
  have hel := checkFrameAux_spec fns _ (cert.defd.getD s #[]) (cmap.getD s #[]) ins row dfPre
    outVC outPC outPE skipped isFoldBr d0 d1 retB 0 hfrm idxL hidxL (Nat.zero_le _)
  rw [hvEq] at hel
  unfold checkEdgeLiveVar at hel
  simp only [hndS, Bool.false_eq_true, ↓reduceIte] at hel
  let cv' := (cmap.getD s #[]).getD v 0
  have hconst_match :
      (match outVC.getD v none, outPC.getD cv'.toNat none with
       | some c1, some c2 => c1 == c2 | _, _ => false) = true →
      f1.getD v 0 = f1'.getD cv'.toNat 0 := by
    intro hm
    cases h1 : outVC.getD v none with
    | none => rw [h1] at hm; cases hm
    | some c1 =>
      rw [h1] at hm
      cases h2 : outPC.getD cv'.toNat none with
      | none => rw [h2] at hm; cases hm
      | some c2 =>
        rw [h2] at hm
        have hceq : c1 = c2 := beq_iff_eq.mp hm
        rw [houtVC v hv c1 h1, houtPC cv'.toNat hcv'_lt c2 h2, hceq]
  rcases hstep with ⟨rfl, rfl, hsk⟩ | ⟨rfl, rfl, rfl, rfl, hnd0, hnd1⟩ | ⟨rfl, rfl, hkept⟩
  · -- Skipped step (`skipped = true`)
    simp only [↓reduceIte] at hel
    rcases hsk with ⟨rfl, hncp, hnd0⟩ | ⟨d, a, hcp, hd0, ha_lt, hla, rfl⟩ |
        ⟨sd0, val, hncp, hd0, hd1, rfl⟩
    · rw [hncp, hnd0, hnct, hnci] at hel
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hel
      have hnd : isDefSlot fns ins v = false := by
        unfold isDefSlot; rw [hnc, hnct, hnci, hnd0]; cases instrDef1? ins <;> rfl
      have hlk := hlback v hv hlS hnd
      rw [hel.2]; exact (hagree_pre v hv hlk hel.1).2
    · rw [hcp] at hel; dsimp only at hel
      by_cases hvd : v = d.toNat
      · subst hvd; simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true] at hel
        rcases hel with hcoal | hcm
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hcoal
          rcases hcoal with ⟨hma, (heq | hpe1) | hpe2⟩
          · dsimp only [AVM.frameSet, AVM.frameGet]
            rw [list_getD_set_self f _ 0 (hflen ▸ hv), heq]
            exact (hagree_pre a.toNat ha_lt hla hma).2
          · dsimp only [AVM.frameSet, AVM.frameGet]
            rw [list_getD_set_self f _ 0 (hflen ▸ hv),
              (hagree_pre a.toNat ha_lt hla hma).2]
            exact (houtPE cv'.toNat hcv'_lt (row.getD a.toNat 0) hpe1).2.symm
          · dsimp only [AVM.frameSet, AVM.frameGet]
            rw [list_getD_set_self f _ 0 (hflen ▸ hv),
              (hagree_pre a.toNat ha_lt hla hma).2]
            have hca_lt := (hagree_pre a.toNat ha_lt hla hma).1
            exact (houtPE (row.getD a.toNat 0).toNat hca_lt cv' hpe2).2
        · exact hconst_match hcm
      · have hne : (v == d.toNat) = false := beq_false_of_ne hvd
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          beq_iff_eq] at hel
        have hd1 : instrDef1? ins = none := by
          obtain rfl := isCopyInstr_inv hcp; rfl
        have hnd : isDefSlot fns ins v = false := by
          unfold isDefSlot; rw [hnc, hnct, hnci, hd1, hd0]; exact hne
        have hlk := hlback v hv hlS hnd
        dsimp only [AVM.frameSet]; rw [list_getD_set_ne f _ 0 (Ne.symm hvd), hel.2]
        exact (hagree_pre v hv hlk hel.1).2
    · rw [hncp, hd0] at hel; dsimp only at hel
      by_cases hvs : v = sd0.toNat
      · subst hvs; simp only [beq_self_eq_true, ↓reduceIte] at hel
        exact hconst_match hel
      · have hne : (v == sd0.toNat) = false := beq_false_of_ne hvs
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          beq_iff_eq] at hel
        have hnd : isDefSlot fns ins v = false := by
          unfold isDefSlot; rw [hnc, hnct, hnci, hd1, hd0]; exact hne
        have hlk := hlback v hv hlS hnd
        dsimp only [AVM.frameSet]; rw [list_getD_set_ne f _ 0 (Ne.symm hvs), hel.2]
        exact (hagree_pre v hv hlk hel.1).2
  · -- Folded branch (`skipped = false, isFoldBr = true`)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hel
    have hnd : isDefSlot fns ins v = false := by unfold isDefSlot; rw [hnc, hnct, hnci, hnd1, hnd0]
    have hlk := hlback v hv hlS hnd
    rw [hel.2]; exact (hagree_pre v hv hlk hel.1).2
  · -- Kept non-call instruction (`skipped = false, isFoldBr = false`)
    simp only [Bool.false_eq_true, ↓reduceIte] at hel
    rcases hkept with ⟨rfl, rfl, hd0, hd1⟩ | ⟨sd0, val, hd0, hd1, rfl, rfl⟩ |
        ⟨sd0, sd1, v0, v1, hd0, hd1, hd01, rfl, rfl⟩
    · rw [hd1, hd0, hnc, hnct, hnci] at hel
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hel
      have hnd : isDefSlot fns ins v = false := by unfold isDefSlot; rw [hnc, hnct, hnci, hd1, hd0]
      have hlk := hlback v hv hlS hnd
      rw [hel.2]; exact (hagree_pre v hv hlk hel.1).2
    · rw [hd1, hd0] at hel; dsimp only at hel
      by_cases hvs : v = sd0.toNat
      · subst hvs; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hel
        dsimp only [AVM.frameSet]
        rw [hel, list_getD_set_self f val 0 (hflen ▸ hv),
          list_getD_set_self f' val 0 (hf'len ▸ (hel ▸ hcv'_lt))]
      · have hne : (v == sd0.toNat) = false := beq_false_of_ne hvs
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hel
        rcases hel with hthru | hcm
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true,
            bne_iff_ne] at hthru
          rcases hthru with ⟨⟨hma, hcv_eq⟩, hneD | hcmD⟩
          · have hnd : isDefSlot fns ins v = false := by
              unfold isDefSlot; rw [hnc, hnct, hnci, hd1, hd0]; exact hne
            have hlk := hlback v hv hlS hnd
            have hneDN : (row.getD v 0).toNat ≠ d0.toNat :=
              fun h => hneD (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
            dsimp only [AVM.frameSet]
            rw [hcv_eq, list_getD_set_ne f val 0 (Ne.symm hvs),
              list_getD_set_ne f' val 0 hneDN.symm]
            exact (hagree_pre v hv hlk hma).2
          · by_cases hcvd : row.getD v 0 = d0
            · have hcvd' : cv' = d0 := hcv_eq.trans hcvd
              exact hconst_match (by rw [hcvd']; exact hcmD)
            · have hnd : isDefSlot fns ins v = false := by
                unfold isDefSlot; rw [hnc, hnct, hnci, hd1, hd0]; exact hne
              have hlk := hlback v hv hlS hnd
              have hneDN : (row.getD v 0).toNat ≠ d0.toNat :=
                fun h => hcvd (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
              dsimp only [AVM.frameSet]
              rw [hcv_eq, list_getD_set_ne f val 0 (Ne.symm hvs),
                list_getD_set_ne f' val 0 hneDN.symm]
              exact (hagree_pre v hv hlk hma).2
        · exact hconst_match hcm
    · rw [hd1, hd0] at hel; dsimp only at hel
      by_cases hv1 : v = sd1.toNat
      · subst hv1; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hel
        dsimp only [AVM.frameSet]
        rw [hel, list_getD_set_self _ v1 0 (by rw [List.length_set, hflen]; exact hv),
          list_getD_set_self _ v1 0 (by rw [List.length_set, hf'len]; exact hel ▸ hcv'_lt)]
      · have hne1 : (v == sd1.toNat) = false := beq_false_of_ne hv1
        simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hel
        by_cases hv0 : v = sd0.toNat
        · subst hv0; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hel
          have hsd_ne : sd0 ≠ sd1 := fun h => hv1 (congrArg UInt16.toNat h)
          have hd_ne : d0 ≠ d1 := hd01 hsd_ne
          have hd_neN : d1.toNat ≠ d0.toNat :=
            fun h => hd_ne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
          rw [hel]; dsimp only [AVM.frameSet]
          rw [list_getD_set_ne _ v1 0 (Ne.symm hv1),
            list_getD_set_self f v0 0 (hflen ▸ hv),
            list_getD_set_ne _ v1 0 hd_neN,
            list_getD_set_self f' v0 0 (hf'len ▸ (hel ▸ hcv'_lt))]
        · have hne0 : (v == sd0.toNat) = false := beq_false_of_ne hv0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
            beq_iff_eq, bne_iff_ne] at hel
          rcases hel with ⟨⟨⟨hma, hcv_eq⟩, hneD0⟩, hneD1⟩
          have hnd : isDefSlot fns ins v = false := by
            unfold isDefSlot; rw [hnc, hnct, hnci, hd1, hd0]; simp [hne0, hne1]
          have hlk := hlback v hv hlS hnd
          have hne0N : (row.getD v 0).toNat ≠ d0.toNat :=
            fun h => hneD0 (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          have hne1N : (row.getD v 0).toNat ≠ d1.toNat :=
            fun h => hneD1 (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          dsimp only [AVM.frameSet]
          rw [hcv_eq, list_getD_set_ne _ v1 0 (Ne.symm hv1), list_getD_set_ne f v0 0 (Ne.symm hv0),
            list_getD_set_ne _ v1 0 hne1N.symm, list_getD_set_ne f' v0 0 hne0N.symm]
          exact (hagree_pre v hv hlk hma).2

end LeanQbe.T.FastInterp.RB64
