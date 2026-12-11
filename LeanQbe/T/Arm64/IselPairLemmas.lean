/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPair
public import LeanQbe.T.Arm64.IselPairLemmas6
public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.Arm64.Targ
public import LeanQbe.T.RegaLemmas4
import LeanQbe.T.Arm64.Regs
import Kraken.SeparationMem
import Kraken.Mem
import LeanQbe.T.OpsLemmas
meta import Lean.Elab.Tactic

/-!
# Soundness of AArch64 `STR`/`LDR` → `STP`/`LDP` Pairing (`IselPairLemmas`)

Proves:
1. Local omnisemantics bi-simulation (`pairStep_effects_iff`, `pairStep_wp_iff`): replacing any
   adjacent pair `[d1, d2]` matched by `pairStep? d1 d2 = some dp` with `[dp]` preserves
   `Effects.All post` and `Program.wp p Q E s` in both directions.
2. Whole-list trace simulation and `Rega.lowerFn` compatibility (`lowerFn_pair_correct`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

section OpInterpNoRealize

open Lean Meta Elab Tactic

private meta def opWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .yes })
    (whnfCore e)

private meta def opUnfoldConst? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  return some ((val.instantiateLevelParams ci.levelParams fn.constLevels!).betaRev e.getAppRevArgs)

private meta def opHasCtorArg (args : Array Lean.Expr) : MetaM Bool := do
  for a in args do
    if (← isConstructorApp (← opWhnf a)) then
      return true
  return false

private meta def opReduceStep (e : Lean.Expr) : MetaM Lean.TransformStep := do
  if !(e.isAppOf ``Operation.interp) then return .continue
  if !(← opHasCtorArg e.getAppArgs) then return .continue
  let base := (``Operation.interp).toString
  let mut cur := e
  for _ in [:8] do
    let some nm := cur.getAppFn.constName? | break
    let s := nm.toString
    if nm == ``Operation.interp || s == base ++ ".match_3" then
      let some u ← opUnfoldConst? cur | break
      cur ← opWhnf u
    else if s.contains "_sparseCasesOn_" then
      cur ← whnf cur
    else
      break
  return .visit cur

private meta def dsimpOpInterpTac : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let tgt' ← Meta.transform (m := MetaM) tgt (pre := opReduceStep)
    if tgt' != tgt then
      replaceMainGoal [← g.replaceTargetDefEq tgt']

end OpInterpNoRealize

local syntax "dsimp_op_interp" : tactic
local elab_rules : tactic
  | `(tactic| dsimp_op_interp) => dsimpOpInterpTac

private theorem opt_none_ne_some {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) :
    P := nomatch h

private theorem bool_false_ne_true {P : Prop} (h : false = true) : P := nomatch h

private theorem ite_some_eq {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y :=
  if hp : P then ⟨hp, Option.some.inj (by rwa [ite_eq_left hp] at h)⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_opt_eq_some {α : Type} {P : Prop} [Decidable P] {o : Option α} {y : α}
    (h : (if P then o else none) = some y) : P ∧ o = some y :=
  if hp : P then ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_elim_eq {α : Type} {P : Prop} [Decidable P] {a b y : α}
    (h : (if P then a else b) = y) : (P ∧ a = y) ∨ (¬P ∧ b = y) :=
  if hp : P then .inl ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else .inr ⟨hp, by rwa [ite_eq_right hp] at h⟩

/-! ## 1. Bitvector, Memory, and Register Disjointness Helpers -/

private theorem addr_add_bytes_disjoint {sc : Nat} (hpos : 0 < sc) (hbound : 2 * sc < 2 ^ 64)
    (a : BitVec 64) {i j : Nat} (hi : i < sc) (hj : j < sc) :
    a + BitVec.ofNat 64 (sc + i) ≠ a + BitVec.ofNat 64 j := by
  bv_omega

private theorem mem_not_mem_At_shift (a : BitVec 64) (bs : List UInt8)
    {sc j : Nat} (hbs : bs.length = sc) (hpos : 0 < sc) (hbound : 2 * sc < 2 ^ 64)
    (hj : j < sc) :
    (a + BitVec.ofNat 64 j) ∉ bs.At (a + BitVec.ofNat 64 sc) := by
  rw [mem_At_iff]
  rintro ⟨i, hi, heq⟩
  rw [hbs] at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
  exact addr_add_bytes_disjoint hpos hbound a hi hj heq.symm

private theorem mem_not_mem_At_base (a : BitVec 64) (bs : List UInt8)
    {sc i : Nat} (hbs : bs.length = sc) (hpos : 0 < sc) (hbound : 2 * sc < 2 ^ 64)
    (hi : i < sc) :
    (a + BitVec.ofNat 64 (sc + i)) ∉ bs.At a := by
  rw [mem_At_iff]
  rintro ⟨j, hj, heq⟩
  rw [hbs] at hj
  exact addr_add_bytes_disjoint hpos hbound a hi hj heq

private theorem map_range_congr_eq {α : Type _} (n : Nat) (f g : Nat → α)
    (h : ∀ i < n, f i = g i) : (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

private theorem mem_loadInt_storeInt_hi (m : Mem 64) (a : BitVec 64) {sc : Nat}
    (hpos : 0 < sc) (hbound : 2 * sc < 2 ^ 64) (v : Int) :
    Mem.loadInt (Mem.storeInt m (a + BitVec.ofNat 64 sc) sc v) a sc = Mem.loadInt m a sc := by
  simp only [mem_loadInt_def, mem_loadBytes_def, mem_storeInt_def, mem_storeBytes_def]
  congr 1; congr 1
  refine map_range_congr_eq sc _ _ fun j hj => ?_
  have hnot : (a + BitVec.ofNat 64 j) ∉ (Int.toBytes sc v).At (a + BitVec.ofNat 64 sc) :=
    mem_not_mem_At_shift a (Int.toBytes sc v) (Int.toBytes_length sc v) hpos hbound hj
  have hnone := ExtHashMap.getElem?_eq_none hnot
  simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union, hnone,
    Option.none_or]

private theorem mem_loadInt_storeInt_lo (m : Mem 64) (a : BitVec 64) {sc : Nat}
    (hpos : 0 < sc) (hbound : 2 * sc < 2 ^ 64) (v : Int) :
    Mem.loadInt (Mem.storeInt m a sc v) (a + BitVec.ofNat 64 sc) sc =
      Mem.loadInt m (a + BitVec.ofNat 64 sc) sc := by
  simp only [mem_loadInt_def, mem_loadBytes_def, mem_storeInt_def, mem_storeBytes_def]
  congr 1; congr 1
  refine map_range_congr_eq sc _ _ fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hnot : (a + BitVec.ofNat 64 (sc + i)) ∉ (Int.toBytes sc v).At a :=
    mem_not_mem_At_base a (Int.toBytes sc v) (Int.toBytes_length sc v) hpos hbound hi
  have hnone := ExtHashMap.getElem?_eq_none hnot
  simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union, hnone,
    Option.none_or]

private theorem mem_storeInt_comm_adjacent (m : Mem 64) (a : BitVec 64) {sc : Nat}
    (hpos : 0 < sc) (hbound : 2 * sc < 2 ^ 64) (vLo vHi : Int) :
    Mem.storeInt (Mem.storeInt m (a + BitVec.ofNat 64 sc) sc vHi) a sc vLo =
      Mem.storeInt (Mem.storeInt m a sc vLo) (a + BitVec.ofNat 64 sc) sc vHi := by
  simp only [mem_storeInt_def, mem_storeBytes_def]
  apply ExtHashMap.ext_getElem?
  intro k
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  by_cases h1 : k ∈ (Int.toBytes sc vLo).At a
  · have h2 : k ∉ (Int.toBytes sc vHi).At (a + BitVec.ofNat 64 sc) := by
      rw [mem_At_iff] at h1 ⊢
      rcases h1 with ⟨j, hj, rfl⟩
      rw [Int.toBytes_length] at hj
      rintro ⟨i, hi, heq⟩
      rw [Int.toBytes_length] at hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      exact addr_add_bytes_disjoint hpos hbound a hi hj heq.symm
    have hnone2 : ((Int.toBytes sc vHi).At (a + BitVec.ofNat 64 sc))[k]? = none :=
      ExtHashMap.getElem?_eq_none h2
    simp only [hnone2, Option.none_or]
  · have hnone1 : ((Int.toBytes sc vLo).At a)[k]? = none := ExtHashMap.getElem?_eq_none h1
    simp only [hnone1, Option.none_or]

private theorem setRegOrZr_comm {w : RegWidth} (regs : Reg64s) (r1 r2 : RegOrZr w)
    (v1 v2 : w.type) (hne : sameRegOrZr r1 r2 = false) :
    (regs.setRegOrZr r1 v1).setRegOrZr r2 v2 =
      (regs.setRegOrZr r2 v2).setRegOrZr r1 v1 := by
  have hdiff : r1 ≠ r2 := of_decide_eq_false hne
  rcases r1 with ⟨x1, w1⟩
  rcases r2 with ⟨x2, w2⟩
  cases w <;> cases x1 <;> cases x2
  all_goals first
    | rfl
    | exact absurd rfl hdiff
    | (rename_i a b
       have hab : a ≠ b := fun e => hdiff (e ▸ rfl)
       exact Reg64s.setXReg_setXReg_comm regs a b _ _ hab)

public theorem getRegOrSp_setRegOrZr_of_noConflict {w : RegWidth} (regs : Reg64s)
    (dst : RegOrZr w) (base : RegOrSp .W64) (v : w.type)
    (hnc : regOrZrConflictsBase dst base = false) :
    (regs.setRegOrZr dst v).getRegOrSp base = regs.getRegOrSp base := by
  cases dst with | low x _ =>
  cases base with | low y =>
  cases x with
  | XZR => cases w <;> cases y <;> rfl
  | reg a =>
    cases y with
    | SP => cases w <;> simp [Reg64s.getRegOrSp_sp64, Reg64s.setRegOrZr_reg64,
        Reg64s.setRegOrZr_reg32]
    | reg b =>
      have hne' : a ≠ b := of_decide_eq_false hnc
      cases w <;> simp [Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne']

public theorem sp_setRegOrZr {w : RegWidth} (regs : Reg64s) (dst : RegOrZr w) (v : w.type) :
    (regs.setRegOrZr dst v).SP = regs.SP := by
  rcases dst with ⟨x, wx⟩
  cases w <;> cases x <;> simp

private theorem regWidth_bytes_pos (w : RegWidth) : 0 < (w : MemWidth).bytes := by
  cases w <;> decide

private theorem regWidth_bytes_bound (w : RegWidth) : 2 * (w : MemWidth).bytes < 2 ^ 64 := by
  cases w <;> decide

private theorem regWidthScale_eq_bytes (w : RegWidth) :
    regWidthScale w = ((w : MemWidth).bytes : Int) := by
  cases w <;> rfl

private theorem addrEval_mkUnindexedImm [Kraken.Labels] (b : RegOrSp .W64) (o : Int64)
    (s : MachineData) (p : Std.Rco Int64) :
    (mkUnindexedImm b o).eval s p =
      (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt), s) := rfl

private theorem addr_plus_width_bytes (bval : BitVec 64) (oLo oHi : Int64) (w : RegWidth)
    (hhi : oHi.toInt = oLo.toInt + ((w : MemWidth).bytes : Int)) :
    BitVec.ofInt 64 (bval.signed + oHi.toInt) =
      BitVec.ofInt 64 (bval.signed + oLo.toInt) + w.bytesv := by
  rw [hhi, ← Int.add_assoc, BitVec.ofInt_add, BitVec.ofInt_natCast]

private theorem loadAll_iff {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop} :
    (s.load addr w ret).All post ↔
      ∃ i, Mem.loadInt s.dmem addr w.bytes = some i ∧ (ret (.ofInt w.bits i) s).All post := by
  simp only [MachineData.load, Kraken.Effects.All_require_read_access]
  cases hm : Mem.loadInt s.dmem addr w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp

private theorem storeAll_iff {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {v : w.type} {next : MachineData → Effects} {post : MachineState → Prop} :
    (s.store addr v next).All post ↔
      (∃ i, Mem.loadInt s.dmem addr w.bytes = some i) ∧
        (next { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  simp only [MachineData.store, Kraken.Effects.All_require_write_access]
  cases hm : Mem.loadInt s.dmem addr w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp

private theorem pairOffsets_spec {w : RegWidth} {o1 o2 lo : Int64} {inOrder : Bool}
    (h : pairOffsets? w o1 o2 = some (lo, inOrder)) :
    (inOrder = true → lo = o1 ∧ o2.toInt = o1.toInt + ((w : MemWidth).bytes : Int)) ∧
    (inOrder = false → lo = o2 ∧ o1.toInt = o2.toInt + ((w : MemWidth).bytes : Int)) := by
  dsimp only [pairOffsets?] at h
  rw [regWidthScale_eq_bytes] at h
  by_cases hc1 : o2.toInt = o1.toInt + ((w : MemWidth).bytes : Int) ∧ pairOffsetOk w o1.toInt = true
  · simp only [hc1.1, hc1.2, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ => ⟨rfl, hc1.1⟩, fun hf => Bool.noConfusion hf⟩
  · simp only [hc1, ite_false] at h
    by_cases hc2 : o1.toInt = o2.toInt + ((w : MemWidth).bytes : Int) ∧
        pairOffsetOk w o2.toInt = true
    · simp only [hc2.1, hc2.2, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨rfl, hc2.1⟩⟩
    · simp only [hc2, ite_false] at h
      cases h

private theorem checkSP_all_eq (b : RegOrSp .W64) (o : Int64) (s : MachineData) (k : Effects)
    (post : MachineState → Prop) :
    (AddrExpr.checkSPAlignment (mkUnindexedImm b o) s (fun _ => k)).All post ↔
      (b = .low .SP .W64 → (s.regs.SP.toBitVec % 16#64 != 0#64) = false) ∧ k.All post := by
  dsimp only [AddrExpr.checkSPAlignment, mkUnindexedImm]
  cases b with | low bsp =>
  cases bsp with
  | SP =>
    simp only [Reg64s.getRegOrSp_sp64]
    by_cases hal : (s.regs.SP.toBitVec % 16#64 != 0#64) = true
    · simp [hal, Kraken.Effects.All]
    · have halF : (s.regs.SP.toBitVec % 16#64 != 0#64) = false := Bool.eq_false_iff.mpr hal
      simp [halF]
  | reg rx => simp

private theorem pairStoreAux_effects_iff {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp)
    [Kraken.Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (Kraken.Directive.instr (Instr.mk w (.STR s1 (mkUnindexedImm b1 o1))))
      s p1
      (fun s₁ =>
        _root_.Directive.interp
          (Kraken.Directive.instr (Instr.mk w (.STR s2 (mkUnindexedImm b2 o2))))
          s₁ p2 next jmp2)
      jmp1).All post ↔
    (dp.interp s p next jmp).All post := by
  delta pairStoreAux? at h
  obtain ⟨hb, h'⟩ := ite_opt_eq_some h; subst hb
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at h'; exact opt_none_ne_some h'
  | some p3 =>
    rcases p3 with ⟨lo, inOrd⟩
    rw [ho] at h'; cases Option.some.inj h'
    have hspec := pairOffsets_spec ho
    dsimp only [_root_.Directive.interp, Instr.interp]
    dsimp_op_interp
    dsimp only [AddrExpr.interpStore]
    simp only [addrEval_mkUnindexedImm, Kraken.Effects.All]
    rw [checkSP_all_eq b1 o1, checkSP_all_eq b1 lo]
    cases inOrd
    · rcases hspec.2 rfl with ⟨hlo, hhi⟩
      rw [hlo]
      simp only [storeAll_iff, Kraken.Effects.All, checkSP_all_eq]
      have had := addr_plus_width_bytes (s.regs.getRegOrSp b1) o2 o1 w hhi
      rw [had]
      have hdisj1 := mem_loadInt_storeInt_lo s.dmem
        (BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt))
        (regWidth_bytes_pos w) (regWidth_bytes_bound w)
      have hdisj2 := mem_loadInt_storeInt_hi s.dmem
        (BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt))
        (regWidth_bytes_pos w) (regWidth_bytes_bound w)
      have hcomm := mem_storeInt_comm_adjacent s.dmem
        (BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt))
        (regWidth_bytes_pos w) (regWidth_bytes_bound w)
      rw [hdisj1, hdisj2, hcomm]
      constructor
      · rintro ⟨hsp, ⟨_, ha1⟩, _, ⟨_, ha2⟩, hq⟩
        exact ⟨hsp, ⟨_, ha2⟩, ⟨_, ha1⟩, hq⟩
      · rintro ⟨hsp, ⟨_, ha2⟩, ⟨_, ha1⟩, hq⟩
        exact ⟨hsp, ⟨_, ha1⟩, hsp, ⟨_, ha2⟩, hq⟩
    · rcases hspec.1 rfl with ⟨hlo, hhi⟩
      rw [hlo]
      simp only [storeAll_iff, Kraken.Effects.All, checkSP_all_eq]
      have had := addr_plus_width_bytes (s.regs.getRegOrSp b1) o1 o2 w hhi
      rw [had]
      constructor
      · rintro ⟨hsp, ⟨_, ha1⟩, _, ⟨_, ha2⟩, hq⟩
        exact ⟨hsp, ⟨_, ha1⟩, ⟨_, ha2⟩, hq⟩
      · rintro ⟨hsp, ⟨_, ha1⟩, ⟨_, ha2⟩, hq⟩
        exact ⟨hsp, ⟨_, ha1⟩, hsp, ⟨_, ha2⟩, hq⟩

private theorem pairLoadAux_effects_iff {w : RegWidth} {r1 r2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairLoadAux? w r1 b1 o1 r2 b2 o2 = some dp)
    [Kraken.Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.LDR r1 (.addr (mkUnindexedImm b1 o1))))) s p1
      (fun s₁ =>
        _root_.Directive.interp
          (Kraken.Directive.instr (Instr.mk w (.LDR r2 (.addr (mkUnindexedImm b2 o2)))))
          s₁ p2 next jmp2)
      jmp1).All post ↔
    (dp.interp s p next jmp).All post := by
  delta pairLoadAux? at h
  obtain ⟨⟨hb, hne, hnc⟩, h'⟩ := ite_opt_eq_some h; subst hb
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at h'; exact opt_none_ne_some h'
  | some p3 =>
    rcases p3 with ⟨lo, inOrd⟩
    rw [ho] at h'; cases Option.some.inj h'
    have hspec := pairOffsets_spec ho
    have hbase_eq : ∀ v, (s.regs.setRegOrZr r1 v).getRegOrSp b1 = s.regs.getRegOrSp b1 :=
      fun v => getRegOrSp_setRegOrZr_of_noConflict s.regs r1 b1 v hnc
    have hsp_eq : ∀ v, (s.regs.setRegOrZr r1 v).SP = s.regs.SP :=
      fun v => sp_setRegOrZr s.regs r1 v
    have hcomm : ∀ v1 v2,
        (s.regs.setRegOrZr r1 v1).setRegOrZr r2 v2 =
        (s.regs.setRegOrZr r2 v2).setRegOrZr r1 v1 :=
      fun v1 v2 => setRegOrZr_comm s.regs r1 r2 v1 v2 hne
    dsimp only [_root_.Directive.interp, Instr.interp]
    dsimp_op_interp
    dsimp only [AddrOrLit.interpLoad, AddrExpr.interpLoad, MachineData.setRegOrZr]
    simp only [addrEval_mkUnindexedImm, Kraken.Effects.All]
    rw [checkSP_all_eq b1 o1, checkSP_all_eq b1 lo]
    cases inOrd
    · rcases hspec.2 rfl with ⟨hlo, hhi⟩
      rw [hlo]
      have had := addr_plus_width_bytes (s.regs.getRegOrSp b1) o2 o1 w hhi
      simp only [loadAll_iff, Kraken.Effects.All, checkSP_all_eq, hsp_eq, hbase_eq, had]
      constructor
      · rintro ⟨hsp, i1, hi1, _, i2, hi2, hpost⟩
        exact ⟨hsp, i2, hi2, i1, hi1, by
          simpa only [Bool.false_eq_true, ite_false, hcomm] using hpost⟩
      · rintro ⟨hsp, i2, hi2, i1, hi1, hpost⟩
        exact ⟨hsp, i1, hi1, hsp, i2, hi2, by
          simpa only [Bool.false_eq_true, ite_false, ← hcomm] using hpost⟩
    · rcases hspec.1 rfl with ⟨hlo, hhi⟩
      rw [hlo]
      have had := addr_plus_width_bytes (s.regs.getRegOrSp b1) o1 o2 w hhi
      simp only [loadAll_iff, Kraken.Effects.All, checkSP_all_eq, hsp_eq, hbase_eq, had]
      constructor
      · rintro ⟨hsp, i1, hi1, _, i2, hi2, hpost⟩
        exact ⟨hsp, i1, hi1, i2, hi2, hpost⟩
      · rintro ⟨hsp, i1, hi1, i2, hi2, hpost⟩
        exact ⟨hsp, i1, hi1, hsp, i2, hi2, hpost⟩

public theorem pairStep_effects_iff {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp)
    [Kraken.Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ => d2.interp s₁ p2 next jmp2) jmp1).All post ↔
    (dp.interp s p next jmp).All post := by
  have fb : selfOrrStep? d1 d2 = some dp →
      ((d1.interp s p1 (fun s₁ => d2.interp s₁ p2 next jmp2) jmp1).All post ↔
       (dp.interp s p next jmp).All post) := fun hs =>
    selfOrrStep_effects_iff hs p1 p2 p s next jmp1 jmp2 jmp post
  delta pairStep? at h
  cases hc1 : pairCand? d1 with
  | none => rw [hc1] at h; exact fb h
  | some c1 =>
    rw [hc1] at h
    cases hc2 : pairCand? d2 with
    | none =>
      rw [hc2] at h
      cases c1 with | store w1 | load w1 => cases w1 <;> exact fb h
    | some c2 =>
      rw [hc2] at h
      cases c1 with
      | store w1 s1 b1 o1 =>
        cases c2 with
        | store w2 s2 b2 o2 =>
          cases w1 <;> cases w2
          · rw [pairCand_toDir hc1, pairCand_toDir hc2]
            exact pairStoreAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post
          · exact fb h
          · exact fb h
          · rw [pairCand_toDir hc1, pairCand_toDir hc2]
            exact pairStoreAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post
        | load _ _ _ _ => cases w1 <;> exact fb h
      | load w1 r1 b1 o1 =>
        cases c2 with
        | store _ _ _ _ => cases w1 <;> exact fb h
        | load w2 r2 b2 o2 =>
          cases w1 <;> cases w2
          · rw [pairCand_toDir hc1, pairCand_toDir hc2]
            exact pairLoadAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post
          · exact fb h
          · exact fb h
          · rw [pairCand_toDir hc1, pairCand_toDir hc2]
            exact pairLoadAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post

/-! ## 1b. Three-Instruction `3 -> 2` Peephole Bisimulation (`pairStep3_effects_iff`) -/

public theorem setRegOrZr_comm_any {w1 w2 : RegWidth} (regs : Reg64s)
    (r1 : RegOrZr w1) (r2 : RegOrZr w2) (v1 : w1.type) (v2 : w2.type)
    (hnc : regOrZrConflictsReg r1 r2 = false) :
    (regs.setRegOrZr r1 v1).setRegOrZr r2 v2 =
      (regs.setRegOrZr r2 v2).setRegOrZr r1 v1 := by
  rcases r1 with ⟨x1, _⟩
  rcases r2 with ⟨x2, _⟩
  cases w1 <;> cases w2 <;> cases x1 <;> cases x2
  all_goals first
    | rfl
    | (rename_i a b
       exact Reg64s.setXReg_setXReg_comm regs a b _ _ (of_decide_eq_false hnc))

public theorem setXReg_setRegOrZr_comm {w : RegWidth} (regs : Reg64s)
    (r : RegOrZr w) (d : XReg) (v1 : w.type) (v2 : BitVec 64)
    (hnc : regOrZrConflictsBase r (.low (.reg d) .W64) = false) :
    (regs.setRegOrZr r v1).setXReg d v2 = (regs.setXReg d v2).setRegOrZr r v1 := by
  rcases r with ⟨x, _⟩
  cases x with
  | XZR => cases w <;> rfl
  | reg a =>
    have hne : a ≠ d := of_decide_eq_false hnc
    cases w <;> exact Reg64s.setXReg_setXReg_comm regs a d _ _ hne

public theorem getRegOrZr_setXReg_of_noConflict {w : RegWidth} (regs : Reg64s)
    (r : RegOrZr w) (d : XReg) (v : BitVec 64)
    (hnc : regOrZrConflictsBase r (.low (.reg d) .W64) = false) :
    (regs.setXReg d v).getRegOrZr r = regs.getRegOrZr r := by
  rcases r with ⟨x, _⟩
  cases x with
  | XZR => cases w <;> rfl
  | reg a =>
    have hne : d ≠ a := fun e => of_decide_eq_false hnc e.symm
    cases w <;> simp [Reg64s.getRegOrZr_reg32, Reg64s.getRegOrZr_reg64,
      Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne]

public theorem getRegOrSp_setXReg_of_ne (regs : Reg64s) (b : RegOrSp .W64)
    (d : XReg) (v : BitVec 64) (hne : b ≠ .low (.reg d) .W64) :
    (regs.setXReg d v).getRegOrSp b = regs.getRegOrSp b := by
  rcases b with ⟨y, _⟩
  cases y with
  | SP => simp [Reg64s.getRegOrSp_sp64, Reg64s.SP_setXReg]
  | reg a =>
    have hne' : d ≠ a := fun e => hne (e ▸ rfl)
    simp [Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne']

public theorem getXReg_setRegOrZr_of_noConflict {w : RegWidth} (regs : Reg64s)
    (r : RegOrZr w) (a : XReg) (v : w.type)
    (hnc : regOrZrConflictsBase r (.low (.reg a) .W64) = false) :
    (regs.setRegOrZr r v).getXReg a = regs.getXReg a := by
  have h := getRegOrSp_setRegOrZr_of_noConflict regs r (.low (.reg a) .W64) v hnc
  simp only [Reg64s.getRegOrSp_reg64] at h
  exact UInt64.eq_of_toBitVec_eq h

public theorem offDisjointBytes_addr_ne {o1 o2 : Int64} {s1 s2 : Nat}
    (h : offDisjointBytes o1 s1 o2 s2 = true) (hs1 : s1 < 2 ^ 64) (hs2 : s2 < 2 ^ 64)
    (bval : BitVec 64) {i j : Nat} (hi : i < s1) (hj : j < s2) :
    BitVec.ofInt 64 (bval.signed + o1.toInt) + BitVec.ofNat 64 i ≠
      BitVec.ofInt 64 (bval.signed + o2.toInt) + BitVec.ofNat 64 j := by
  simp only [offDisjointBytes, decide_eq_true_eq] at h
  have h1 : BitVec.ofInt 64 (bval.signed + o1.toInt) = bval + o1.toBitVec := by
    rw [BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt]
  have h2 : BitVec.ofInt 64 (bval.signed + o2.toInt) = bval + o2.toBitVec := by
    rw [BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt, Int64.toInt, BitVec.ofInt_toInt]
  rw [h1, h2]
  intro heq
  have hsub : BitVec.ofNat 64 i = (o2.toBitVec - o1.toBitVec) + BitVec.ofNat 64 j := by
    bv_omega
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

public theorem offDisjoint_addr_ne {o1 o2 : Int64} {w1 w2 : RegWidth}
    (h : offDisjoint o1 w1 o2 w2 = true) (bval : BitVec 64)
    {i j : Nat} (hi : i < (w1 : MemWidth).bytes) (hj : j < (w2 : MemWidth).bytes) :
    BitVec.ofInt 64 (bval.signed + o1.toInt) + BitVec.ofNat 64 i ≠
      BitVec.ofInt 64 (bval.signed + o2.toInt) + BitVec.ofNat 64 j := by
  have hs1 : (regWidthScale w1).toNat = (w1 : MemWidth).bytes := by cases w1 <;> rfl
  have hs2 : (regWidthScale w2).toNat = (w2 : MemWidth).bytes := by cases w2 <;> rfl
  have hb1 : (w1 : MemWidth).bytes < 2 ^ 64 := by cases w1 <;> decide
  have hb2 : (w2 : MemWidth).bytes < 2 ^ 64 := by cases w2 <;> decide
  dsimp only [offDisjoint] at h
  rw [hs1, hs2] at h
  exact offDisjointBytes_addr_ne h hb1 hb2 bval hi hj

public theorem mem_loadInt_storeInt_disjoint (m : Mem 64) (a1 a2 : BitVec 64) {sc1 sc2 : Nat}
    (hdisj : ∀ i < sc1, ∀ j < sc2, a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j) (v1 : Int) :
    Mem.loadInt (Mem.storeInt m a1 sc1 v1) a2 sc2 = Mem.loadInt m a2 sc2 := by
  simp only [mem_loadInt_def, mem_loadBytes_def, mem_storeInt_def, mem_storeBytes_def]
  congr 1; congr 1
  refine map_range_congr_eq sc2 _ _ fun j hj => ?_
  have hnot : (a2 + BitVec.ofNat 64 j) ∉ (Int.toBytes sc1 v1).At a1 := by
    rw [mem_At_iff]
    rintro ⟨i, hi, heq⟩
    rw [Int.toBytes_length] at hi
    exact hdisj i hi j hj heq.symm
  have hnone := ExtHashMap.getElem?_eq_none hnot
  simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union, hnone,
    Option.none_or]

public theorem mem_storeInt_comm_disjoint (m : Mem 64) (a1 a2 : BitVec 64) {sc1 sc2 : Nat}
    (hdisj : ∀ i < sc1, ∀ j < sc2, a1 + BitVec.ofNat 64 i ≠ a2 + BitVec.ofNat 64 j)
    (v1 v2 : Int) :
    Mem.storeInt (Mem.storeInt m a1 sc1 v1) a2 sc2 v2 =
      Mem.storeInt (Mem.storeInt m a2 sc2 v2) a1 sc1 v1 := by
  simp only [mem_storeInt_def, mem_storeBytes_def]
  apply ExtHashMap.ext_getElem?
  intro k
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  by_cases h1 : k ∈ (Int.toBytes sc1 v1).At a1
  · have h2 : k ∉ (Int.toBytes sc2 v2).At a2 := by
      rw [mem_At_iff] at h1 ⊢
      rcases h1 with ⟨i, hi, rfl⟩
      rw [Int.toBytes_length] at hi
      rintro ⟨j, hj, heq⟩
      rw [Int.toBytes_length] at hj
      exact hdisj i hi j hj heq
    have hnone2 : ((Int.toBytes sc2 v2).At a2)[k]? = none := ExtHashMap.getElem?_eq_none h2
    simp only [hnone2, Option.none_or]
  · have hnone1 : ((Int.toBytes sc1 v1).At a1)[k]? = none := ExtHashMap.getElem?_eq_none h1
    simp only [hnone1, Option.none_or]

/-- 64-bit effective address value computed by both `mkIndexedAddr` and `mkAddIdxX16`. -/
@[expose] public def idxAddrVal (regs : Reg64s) (rb ri : XReg) (zext : Bool)
    (amt : MemExtendAmount) :
    BitVec 64 :=
  let rbv := (regs.getXReg rb).toBitVec
  let riv := (regs.getXReg ri).toBitVec
  let ext := if zext then (riv.take 32).unsigned else riv.unsigned
  let sh := match amt with
    | .E0 => ext | .E1 => ext <<< 1 | .E2 => ext <<< 2 | .E3 => ext <<< 3
  BitVec.ofInt 64 (rbv.signed + sh)

public theorem idxAddrVal_congr {r1 r2 : Reg64s} {rb ri : XReg} {zext : Bool}
    {amt : MemExtendAmount}
    (hb : r1.getXReg rb = r2.getXReg rb) (hi : r1.getXReg ri = r2.getXReg ri) :
    idxAddrVal r1 rb ri zext amt = idxAddrVal r2 rb ri zext amt := by
  dsimp only [idxAddrVal]; rw [hb, hi]

private theorem mkIndexedAddr_eval [Kraken.Labels] (rb ri : XReg) (zext : Bool)
    (amt : MemExtendAmount) (s : MachineData) (p : Std.Rco Int64) :
    (mkIndexedAddr rb ri zext amt).eval s p = (idxAddrVal s.regs rb ri zext amt, s) := by
  cases zext <;> cases amt <;> (
    dsimp only [mkIndexedAddr, idxAddrVal, AddrExpr.eval, MemExtRegExpr.interp,
      BitVec.apply_mem_extend, RegOrZr.base, MemWidth.bits]
    simp [Reg64s.getRegOrSp_reg64, Reg64s.getRegOrZr64])

private theorem mkAddIdxX16_all_iff [Kraken.Labels] (rb ri : XReg) (zext : Bool)
    (amt : MemExtendAmount) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkAddIdxX16 rb ri zext amt).interp s p next jmp).All post ↔
      (next { s with regs :=
        s.regs.setXReg .X16 (idxAddrVal s.regs rb ri zext amt) }).All post := by
  have hsh : ∀ (k : Nat) (rbv riv : BitVec 64),
      rbv + (riv <<< k) = BitVec.ofInt 64 (rbv.signed + (riv.unsigned <<< k)) := by
    intro k rbv riv
    rw [BitVec.signed, BitVec.unsigned, BitVec.ofInt_add, BitVec.ofInt_toInt]
    congr 1
  have hsh0 : ∀ (rbv riv : BitVec 64),
      rbv + riv = BitVec.ofInt 64 (rbv.signed + riv.unsigned) := by
    intro rbv riv
    simpa [BitVec.shiftLeft_zero] using hsh 0 rbv riv
  have hext : ∀ (rbv : BitVec 64) (off : Int),
      rbv + BitVec.ofInt 64 off = BitVec.ofInt 64 (rbv.signed + off) := by
    intro rbv off
    rw [BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt]
  cases zext with
  | false =>
    cases amt <;> (
      dsimp only [mkAddIdxX16, memExtToInt64, idxAddrVal]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [_root_.Directive.interp, Instr.interp]
      dsimp_op_interp
      dsimp only [ShiftRegExpr.interp, MachineData.setRegOrZr]
      simp only [Reg64s.setRegOrZr_reg64, Reg64s.getRegOrZr_reg64, Kraken.Effects.All]
      first
      | rw [show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hsh0]
      | rw [show (Int64.toInt 1).toNat = 1 from rfl, hsh]
      | rw [show (Int64.toInt 2).toNat = 2 from rfl, hsh]
      | rw [show (Int64.toInt 3).toNat = 3 from rfl, hsh])
  | true =>
    cases amt <;> (
      dsimp only [mkAddIdxX16, memExtToExt, idxAddrVal]
      simp only [↓reduceIte]
      dsimp only [_root_.Directive.interp, Instr.interp]
      dsimp_op_interp
      dsimp only [ExtOrImmReg.interp, ExtRegExpr.interp, BitVec.apply_extend,
        MachineData.setRegOrSp, RegWidth.bits, MemWidth.bits, RegOrZr.base]
      simp only [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_reg64, Reg64s.getRegOrZr64,
        Kraken.Effects.All, hext])

private theorem movImmDst_all_iff {d2 : Directive} {d : XReg} (hm : movImmDst? d2 = some d) :
    ∃ v : BitVec 64, ∀ [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
      (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (post : MachineState → Prop),
      (d2.interp s p next jmp).All post ↔
        (next { s with regs := s.regs.setXReg d v }).All post := by
  cases d2 with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some hm
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | @MOVZ w dst ce sh =>
      cases w with | W32 => exact opt_none_ne_some hm | W64 =>
      rcases dst with ⟨rd⟩; cases rd <;> cases ce <;> try exact opt_none_ne_some hm
      rename_i imm; cases Option.some.inj hm
      exact ⟨((BitVec.ofInt 64 (Int64.toInt imm)) &&& 0xFFFF#64) <<< sh.toNat,
        fun _ _ _ _ _ => Iff.rfl⟩
    | @MOVN w dst ce sh =>
      cases w with | W32 => exact opt_none_ne_some hm | W64 =>
      rcases dst with ⟨rd⟩; cases rd <;> cases ce <;> try exact opt_none_ne_some hm
      rename_i imm; cases Option.some.inj hm
      exact ⟨~~~(((BitVec.ofInt 64 (Int64.toInt imm)) &&& 0xFFFF#64) <<< sh.toNat),
        fun _ _ _ _ _ => Iff.rfl⟩
    | @ORR_i w dst rn ce =>
      cases w with | W32 => exact opt_none_ne_some hm | W64 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩
      cases rd <;> cases rn0 <;> cases ce <;> try exact opt_none_ne_some hm
      rename_i imm; cases Option.some.inj hm
      refine ⟨BitVec.ofInt 64 (Int64.toInt imm), fun s p next jmp post => ?_⟩
      dsimp only [_root_.Directive.interp, Instr.interp]
      dsimp_op_interp
      dsimp only [ConstExpr.interp!, MachineData.setRegOrSp, RegWidth.bits, MemWidth.bits]
      simp only [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrZr_xzr, Kraken.Effects.All]
      have hz : (0 : BitVec 64) ||| BitVec.ofInt 64 (Int64.toInt imm) =
          BitVec.ofInt 64 (Int64.toInt imm) := BitVec.zero_or
      rw [hz]
    | _ => first | exact opt_none_ne_some hm | (cases ‹RegWidth› <;> exact opt_none_ne_some hm)

private theorem checkSP_mkIndexedAddr (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount)
    (s : MachineData) (k : Unit → Effects) :
    (mkIndexedAddr rb ri zext amt).checkSPAlignment s k = k () := rfl

public theorem str_unindexed_all_iff [Kraken.Labels] {w : RegWidth} (src : RegOrZr w)
    (b : RegOrSp .W64) (o : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (Kraken.Directive.instr (Instr.mk w (.STR src (mkUnindexedImm b o))))
      s p next jmp).All post ↔
    (b = .low .SP .W64 → (s.regs.SP.toBitVec % 16#64 != 0#64) = false) ∧
    (∃ i, Mem.loadInt s.dmem (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
      (w : MemWidth).bytes = some i) ∧
    (next { s with dmem := (Mem.storeInt s.dmem
      (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
      (w : MemWidth).bytes (s.regs.getRegOrZr src).toInt) }).All post := by
  dsimp only [_root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [AddrExpr.interpStore]
  simp only [addrEval_mkUnindexedImm, checkSP_all_eq, storeAll_iff, Kraken.Effects.All]

public theorem ldr_unindexed_all_iff [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w)
    (b : RegOrSp .W64) (o : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.LDR dst (.addr (mkUnindexedImm b o)))))
      s p next jmp).All post ↔
    (b = .low .SP .W64 → (s.regs.SP.toBitVec % 16#64 != 0#64) = false) ∧
    ∃ i, Mem.loadInt s.dmem (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
      (w : MemWidth).bytes = some i ∧
      (next { s with regs := s.regs.setRegOrZr dst (.ofInt (w : MemWidth).bits i) }).All post := by
  dsimp only [_root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [AddrOrLit.interpLoad, AddrExpr.interpLoad, MachineData.setRegOrZr]
  simp only [addrEval_mkUnindexedImm, checkSP_all_eq, loadAll_iff, Kraken.Effects.All]

private theorem str_indexed_all_iff [Kraken.Labels] {w : RegWidth} (src : RegOrZr w)
    (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.STR src (mkIndexedAddr rb ri zext amt))))
      s p next jmp).All post ↔
    (∃ i, Mem.loadInt s.dmem (idxAddrVal s.regs rb ri zext amt) (w : MemWidth).bytes = some i) ∧
    (next { s with dmem := (Mem.storeInt s.dmem (idxAddrVal s.regs rb ri zext amt)
      (w : MemWidth).bytes (s.regs.getRegOrZr src).toInt) }).All post := by
  dsimp only [_root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [AddrExpr.interpStore]
  simp only [checkSP_mkIndexedAddr, mkIndexedAddr_eval, storeAll_iff, Kraken.Effects.All]

private theorem ldr_indexed_all_iff [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w)
    (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.LDR dst (.addr (mkIndexedAddr rb ri zext amt)))))
      s p next jmp).All post ↔
    ∃ i, Mem.loadInt s.dmem (idxAddrVal s.regs rb ri zext amt) (w : MemWidth).bytes = some i ∧
      (next { s with regs := s.regs.setRegOrZr dst (.ofInt (w : MemWidth).bits i) }).All post := by
  dsimp only [_root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [AddrOrLit.interpLoad, AddrExpr.interpLoad, MachineData.setRegOrZr]
  simp only [checkSP_mkIndexedAddr, mkIndexedAddr_eval, loadAll_iff, Kraken.Effects.All]

private theorem pairStep3Idx_store_effects_iff {w : RegWidth} {t1 t2 : RegOrZr w}
    {rb ri : XReg} {zext : Bool} {amt : MemExtendAmount} {o3 : Int64} {dp2 : Directive}
    (hnc1 : regOrZrConflictsBase t1 (.low (.reg .X16) .W64) = false)
    (hp : pairStoreAux? w t1 (.low (.reg .X16) .W64) 0 t2 (.low (.reg .X16) .W64) o3 = some dp2)
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.STR t1 (mkIndexedAddr rb ri zext amt)))) s p1
      (fun s₁ =>
        (mkAddIdxX16 rb ri zext amt).interp s₁ p2 (fun s₂ =>
          _root_.Directive.interp
            (Kraken.Directive.instr
              (Instr.mk w (.STR t2 (mkUnindexedImm (.low (.reg .X16) .W64) o3))))
            s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    ((mkAddIdxX16 rb ri zext amt).interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  let addr := idxAddrVal s.regs rb ri zext amt
  let sAdd : MachineData := { s with regs := s.regs.setXReg .X16 addr }
  rw [mkAddIdxX16_all_iff rb ri zext amt s q1]
  rw [← pairStoreAux_effects_iff hp p1 p3 q2 sAdd next jmp1 jmp3 j2 post]
  rw [str_indexed_all_iff, mkAddIdxX16_all_iff]
  simp only [str_unindexed_all_iff, sAdd, addr,
    getRegOrZr_setXReg_of_noConflict s.regs t1 .X16 _ hnc1,
    Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
    Int64.toInt_zero, Int.add_zero, BitVec.signed, BitVec.ofInt_toInt,
    RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]

private theorem pairStep3Idx_load_effects_iff {w : RegWidth} {t1 t2 : RegOrZr w}
    {rb ri : XReg} {zext : Bool} {amt : MemExtendAmount} {o3 : Int64} {dp2 : Directive}
    (hnc16 : regOrZrConflictsBase t1 (.low (.reg .X16) .W64) = false)
    (hncb : regOrZrConflictsBase t1 (.low (.reg rb) .W64) = false)
    (hnci : regOrZrConflictsBase t1 (.low (.reg ri) .W64) = false)
    (hp : pairLoadAux? w t1 (.low (.reg .X16) .W64) 0 t2 (.low (.reg .X16) .W64) o3 = some dp2)
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.LDR t1 (.addr (mkIndexedAddr rb ri zext amt))))) s p1
      (fun s₁ =>
        (mkAddIdxX16 rb ri zext amt).interp s₁ p2 (fun s₂ =>
          _root_.Directive.interp
            (Kraken.Directive.instr
              (Instr.mk w (.LDR t2 (.addr (mkUnindexedImm (.low (.reg .X16) .W64) o3)))))
            s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    ((mkAddIdxX16 rb ri zext amt).interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  let addr := idxAddrVal s.regs rb ri zext amt
  let sAdd : MachineData := { s with regs := s.regs.setXReg .X16 addr }
  rw [mkAddIdxX16_all_iff rb ri zext amt s q1]
  rw [← pairLoadAux_effects_iff hp p1 p3 q2 sAdd next jmp1 jmp3 j2 post]
  have hval : ∀ v : w.type,
      idxAddrVal (s.regs.setRegOrZr t1 v) rb ri zext amt = addr := fun v =>
    idxAddrVal_congr
      (getXReg_setRegOrZr_of_noConflict s.regs t1 rb v hncb)
      (getXReg_setRegOrZr_of_noConflict s.regs t1 ri v hnci)
  have hcomm : ∀ v : w.type,
      (s.regs.setRegOrZr t1 v).setXReg .X16 addr = (s.regs.setXReg .X16 addr).setRegOrZr t1 v :=
    fun v => setXReg_setRegOrZr_comm s.regs t1 .X16 v addr hnc16
  rw [ldr_indexed_all_iff, ldr_unindexed_all_iff]
  simp only [mkAddIdxX16_all_iff, sAdd, addr, hval, hcomm,
    Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
    Int64.toInt_zero, Int.add_zero, BitVec.signed, BitVec.ofInt_toInt,
    RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]

private theorem pairStep3IdxAux_effects_iff {isStore : Bool} {w : RegWidth} {t1 : RegOrZr w}
    {a1 : AddrExpr} {d2 d3 dp1 dp2 : Directive}
    (h : pairStep3IdxAux? isStore w t1 a1 d2 d3 = some (dp1, dp2))
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (if isStore then Kraken.Directive.instr (Instr.mk w (.STR t1 a1))
      else Kraken.Directive.instr (Instr.mk w (.LDR t1 (.addr a1)))) s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  delta pairStep3IdxAux? at h
  cases hi : indexedAddr? a1 with
  | none => rw [hi] at h; exact opt_none_ne_some h
  | some idx =>
    rcases idx with ⟨rb, ri, zext, amt⟩; rw [hi] at h
    have ha1 := mkIndexedAddr_of_indexedAddr hi; subst ha1
    cases hc3 : pairCand? d3 with
    | none => rw [hc3] at h; exact opt_none_ne_some h
    | some c3 =>
      rw [hc3] at h; have hd3 := pairCand_toDir hc3; subst hd3
      obtain ⟨⟨hd2, _, _, hnc16⟩, h'⟩ := ite_opt_eq_some h; subst hd2
      cases c3 with
      | store w3 _ _ _ | load w3 _ _ _ =>
        cases isStore <;> cases w <;> cases w3 <;> try exact opt_none_ne_some h'
        all_goals
          obtain ⟨hc, h''⟩ := ite_opt_eq_some h'
          rcases Option.map_eq_some_iff.mp h'' with ⟨q, hq, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          first
          | (subst hc
             exact pairStep3Idx_store_effects_iff hnc16 hq p1 p2 p3 q1 q2 s next
               jmp1 jmp2 jmp3 j1 j2 post)
          | (rcases hc with ⟨hb3, hncb, hnci⟩; subst hb3
             exact pairStep3Idx_load_effects_iff hnc16 hncb hnci hq p1 p2 p3 q1 q2 s next
               jmp1 jmp2 jmp3 j1 j2 post)

private theorem pairStep3Idx_effects_iff {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Idx? d1 d2 d3 = some (dp1, dp2))
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  cases pairStep3Idx_spec h with
  | str _ _ _ ha | ldr _ _ _ ha =>
    exact pairStep3IdxAux_effects_iff ha p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post

private theorem pairStep3Mov_store_effects_iff {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {d : XReg} {d2 dp2 : Directive}
    (hm : movImmDst? d2 = some d)
    (hb : b1 ≠ .low (.reg d) .W64)
    (hs1 : regOrZrConflictsBase s1 (.low (.reg d) .W64) = false)
    (hp : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp2)
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.STR s1 (mkUnindexedImm b1 o1)))) s p1
      (fun s₁ =>
        d2.interp s₁ p2 (fun s₂ =>
          _root_.Directive.interp
            (Kraken.Directive.instr (Instr.mk w (.STR s2 (mkUnindexedImm b2 o2))))
            s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (d2.interp s q1 (fun s₁ => dp2.interp s₁ q2 next j2) j1).All post := by
  obtain ⟨v, hv⟩ := movImmDst_all_iff hm
  rw [hv s q1]
  rw [← pairStoreAux_effects_iff hp p1 p3 q2 { s with regs := s.regs.setXReg d v } next
    jmp1 jmp3 j2 post]
  rw [str_unindexed_all_iff, hv]
  simp only [str_unindexed_all_iff, Reg64s.SP_setXReg,
    getRegOrSp_setXReg_of_ne s.regs b1 d v hb,
    getRegOrZr_setXReg_of_noConflict s.regs s1 d v hs1]

private theorem pairStep3Mov_effects_iff {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mov? d1 d2 d3 = some (dp1, dp2))
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  delta pairStep3Mov? at h
  cases hc1 : pairCand? d1 with
  | none => rw [hc1] at h; exact opt_none_ne_some h
  | some c1 =>
    rw [hc1] at h
    cases hm : movImmDst? d2 with
    | none =>
      rw [hm] at h
      cases c1 with
      | store w1 => cases w1 <;> exact opt_none_ne_some h
      | load => exact opt_none_ne_some h
    | some d =>
      rw [hm] at h
      cases hc3 : pairCand? d3 with
      | none =>
        rw [hc3] at h
        cases c1 with
        | store w1 => cases w1 <;> exact opt_none_ne_some h
        | load => exact opt_none_ne_some h
      | some c3 =>
        rw [hc3] at h
        have hd1 := pairCand_toDir hc1; have hd3 := pairCand_toDir hc3; subst hd1 hd3
        cases c1 <;> cases c3 <;> rename_i w1 _ _ _ w3 _ _ _ <;> cases w1 <;> cases w3 <;>
          try exact opt_none_ne_some h
        all_goals
          obtain ⟨hcond, h⟩ := ite_opt_eq_some h
          rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact pairStep3Mov_store_effects_iff hm hcond.1 hcond.2 hq p1 p2 p3 q1 q2 s next
            jmp1 jmp2 jmp3 j1 j2 post

private theorem pairStep3Mem_load_effects_iff {w1 w2 : RegWidth} {r1 r3 : RegOrZr w1}
    {r2 : RegOrZr w2} {b1 b2 b3 : RegOrSp .W64} {o1 o2 o3 : Int64} {dp2 : Directive}
    (hnc1 : regOrZrConflictsBase r1 b2 = false)
    (hnc2 : regOrZrConflictsBase r2 b1 = false)
    (hnc12 : regOrZrConflictsReg r1 r2 = false)
    (hp : pairLoadAux? w1 r1 b1 o1 r3 b3 o3 = some dp2)
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w1 (.LDR r1 (.addr (mkUnindexedImm b1 o1))))) s p1
      (fun s₁ =>
        _root_.Directive.interp
          (Kraken.Directive.instr (Instr.mk w2 (.LDR r2 (.addr (mkUnindexedImm b2 o2))))) s₁ p2
          (fun s₂ =>
            _root_.Directive.interp
              (Kraken.Directive.instr (Instr.mk w1 (.LDR r3 (.addr (mkUnindexedImm b3 o3)))))
              s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w2 (.LDR r2 (.addr (mkUnindexedImm b2 o2))))) s q1
      (fun s₁ => dp2.interp s₁ q2 next j2) j1).All post := by
  rw [ldr_unindexed_all_iff, ldr_unindexed_all_iff]
  simp only [ldr_unindexed_all_iff, ← pairLoadAux_effects_iff hp p1 p3 q2 _ next jmp1 jmp3 j2 post,
    sp_setRegOrZr,
    getRegOrSp_setRegOrZr_of_noConflict s.regs r1 b2 _ hnc1,
    getRegOrSp_setRegOrZr_of_noConflict s.regs r2 b1 _ hnc2]
  constructor
  · rintro ⟨hsp1, i1, hi1, hsp2, i2, hi2, hpost⟩
    refine ⟨hsp2, i2, hi2, hsp1, i1, hi1, ?_⟩
    rwa [setRegOrZr_comm_any s.regs r2 r1 _ _ (by
      rcases r1 with ⟨x1, _⟩; rcases r2 with ⟨x2, _⟩
      cases x1 <;> cases x2 <;>
        first | rfl | exact decide_eq_false (Ne.symm (of_decide_eq_false hnc12)))]
  · rintro ⟨hsp2, i2, hi2, hsp1, i1, hi1, hpost⟩
    refine ⟨hsp1, i1, hi1, hsp2, i2, hi2, ?_⟩
    rwa [setRegOrZr_comm_any s.regs r1 r2 _ _ hnc12]

private theorem pairStep3Mem_store_effects_iff {w1 w2 : RegWidth} {s1 s3 : RegOrZr w1}
    {s2 : RegOrZr w2} {b1 b3 : RegOrSp .W64} {o1 o2 o3 : Int64} {dp2 : Directive}
    (hdisj : offDisjoint o1 w1 o2 w2 = true)
    (hp : pairStoreAux? w1 s1 b1 o1 s3 b3 o3 = some dp2)
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w1 (.STR s1 (mkUnindexedImm b1 o1)))) s p1
      (fun s₁ =>
        _root_.Directive.interp
          (Kraken.Directive.instr (Instr.mk w2 (.STR s2 (mkUnindexedImm b1 o2)))) s₁ p2
          (fun s₂ =>
            _root_.Directive.interp
              (Kraken.Directive.instr (Instr.mk w1 (.STR s3 (mkUnindexedImm b3 o3))))
              s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w2 (.STR s2 (mkUnindexedImm b1 o2)))) s q1
      (fun s₁ => dp2.interp s₁ q2 next j2) j1).All post := by
  rw [str_unindexed_all_iff, str_unindexed_all_iff]
  simp only [str_unindexed_all_iff, ← pairStoreAux_effects_iff hp p1 p3 q2 _ next jmp1 jmp3 j2 post]
  have hne : ∀ i < (w1 : MemWidth).bytes, ∀ j < (w2 : MemWidth).bytes,
      BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o1.toInt) + BitVec.ofNat 64 i ≠
        BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt) + BitVec.ofNat 64 j :=
    fun _ hi _ hj => offDisjoint_addr_ne hdisj (s.regs.getRegOrSp b1) hi hj
  have hne' : ∀ j < (w2 : MemWidth).bytes, ∀ i < (w1 : MemWidth).bytes,
      BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o2.toInt) + BitVec.ofNat 64 j ≠
        BitVec.ofInt 64 ((s.regs.getRegOrSp b1).signed + o1.toInt) + BitVec.ofNat 64 i :=
    fun j hj i hi => (hne i hi j hj).symm
  have hl1 := mem_loadInt_storeInt_disjoint s.dmem _ _ hne (s.regs.getRegOrZr s1).toInt
  have hl2 := mem_loadInt_storeInt_disjoint s.dmem _ _ hne' (s.regs.getRegOrZr s2).toInt
  have hcomm := mem_storeInt_comm_disjoint s.dmem _ _ hne
    (s.regs.getRegOrZr s1).toInt (s.regs.getRegOrZr s2).toInt
  rw [hl1, hl2, hcomm]
  constructor
  · rintro ⟨hsp, h1, _, h2, hpost⟩
    exact ⟨hsp, h2, hsp, h1, hpost⟩
  · rintro ⟨hsp, h2, _, h1, hpost⟩
    exact ⟨hsp, h1, hsp, h2, hpost⟩

private theorem pairStep3Mem_effects_iff {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mem? d1 d2 d3 = some (dp1, dp2))
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  delta pairStep3Mem? at h
  cases hc1 : pairCand? d1 with
  | none => rw [hc1] at h; exact opt_none_ne_some h
  | some c1 =>
    rw [hc1] at h
    cases hc2 : pairCand? d2 with
    | none =>
      rw [hc2] at h; cases c1 with | store w1 | load w1 => cases w1 <;> exact opt_none_ne_some h
    | some c2 =>
      rw [hc2] at h
      cases hc3 : pairCand? d3 with
      | none =>
        rw [hc3] at h
        cases c1 <;> cases c2 <;> rename_i w1 _ _ _ _ _ _ _ <;> cases w1 <;>
          exact opt_none_ne_some h
      | some c3 =>
        rw [hc3] at h
        have hd1 := pairCand_toDir hc1
        have hd2 := pairCand_toDir hc2
        have hd3 := pairCand_toDir hc3
        subst hd1 hd2 hd3
        cases c1 <;> cases c2 <;> cases c3 <;> rename_i w1 _ _ _ _ _ _ _ w3 _ _ _ <;>
          cases w1 <;> cases w3 <;> try exact opt_none_ne_some h
        all_goals
          obtain ⟨hcond, h⟩ := ite_opt_eq_some h
          rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          first
          | (rcases hcond with ⟨rfl, hdisj⟩
             exact pairStep3Mem_store_effects_iff hdisj hq p1 p2 p3 q1 q2 s next
               jmp1 jmp2 jmp3 j1 j2 post)
          | (rcases hcond with ⟨hnc1, hnc2, hnc12⟩
             exact pairStep3Mem_load_effects_iff hnc1 hnc2 hnc12 hq p1 p2 p3 q1 q2 s next
               jmp1 jmp2 jmp3 j1 j2 post)

public theorem mkAddImm64_all_iff [Kraken.Labels] (rd rn : XReg) (imm : Int64) (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkAddImm64 rd rn imm).interp s p next jmp).All post ↔
      (next (wr s rd ((s.regs.getXReg rn).toBitVec + BitVec.ofInt 64 imm.toInt))).All post := by
  dsimp only [mkAddImm64, _root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, RegWidth.bits, wr]
  simp only [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_reg64, Kraken.Effects.All]

public theorem mkSubImm64_all_iff [Kraken.Labels] (rd rn : XReg) (imm : Int64) (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    ((mkSubImm64 rd rn imm).interp s p next jmp).All post ↔
      (next (wr s rd ((s.regs.getXReg rn).toBitVec - BitVec.ofInt 64 imm.toInt))).All post := by
  dsimp only [mkSubImm64, _root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, RegWidth.bits, wr]
  simp only [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_reg64, Kraken.Effects.All]

private theorem add_imm_offset_eq (base : BitVec 64) (imm o : Int64) :
    BitVec.ofInt 64 ((base + BitVec.ofInt 64 imm.toInt).signed + o.toInt) =
      BitVec.ofInt 64 (base.signed + (imm + o).toInt) := by
  have h1 : (imm + o).toBitVec = imm.toBitVec + o.toBitVec := rfl
  have h2 : ∀ x : Int64, BitVec.ofInt 64 x.toInt = x.toBitVec := fun x => by
    change BitVec.ofInt 64 x.toBitVec.toInt = x.toBitVec; exact BitVec.ofInt_toInt
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.signed, BitVec.signed,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, h2, h2, h2, h1, BitVec.add_assoc]

private theorem pairStep3Add_effects_iff {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Add? d1 d2 d3 = some (dp1, dp2))
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  delta pairStep3Add? at h
  cases ha : addImm64? d1 with | none => rw [ha] at h; exact opt_none_ne_some h | some a =>
  rcases a with ⟨rd, rb, imm⟩; rw [ha] at h
  cases hc2 : pairCand? d2 with | none => rw [hc2] at h; exact opt_none_ne_some h | some c2 =>
  rw [hc2] at h
  cases hc3 : pairCand? d3 with | none => rw [hc3] at h; exact opt_none_ne_some h | some c3 =>
  rw [hc3] at h; obtain ⟨hne, h1⟩ := ite_opt_eq_some h
  have hd1 := addImm64_eq ha; have hd2 := pairCand_toDir hc2; have hd3 := pairCand_toDir hc3
  subst hd1 hd2 hd3
  cases c2 <;> cases c3 <;> try exact opt_none_ne_some h1
  · rcases ite_elim_eq h1 with ⟨hb2, h2⟩ | ⟨_, h2⟩
    · subst hb2; obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [mkAddImm64_all_iff, mkAddImm64_all_iff,
        ← pairStep_effects_iff hq p2 p3 q2 _ next jmp2 jmp3 j2 post]
      dsimp only [PairCand.toDir]
      simp only [str_unindexed_all_iff, wr, Reg64s.getRegOrSp_reg64,
        Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne,
        UInt64.toBitVec_ofBitVec, add_imm_offset_eq,
        RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
    · obtain ⟨hb3, h3⟩ := ite_opt_eq_some h2; subst hb3
      obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [mkAddImm64_all_iff, mkAddImm64_all_iff,
        ← pairStep_effects_iff hq p2 p3 q2 _ next jmp2 jmp3 j2 post]
      dsimp only [PairCand.toDir]
      simp only [str_unindexed_all_iff, wr, Reg64s.getRegOrSp_reg64,
        Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne,
        UInt64.toBitVec_ofBitVec, add_imm_offset_eq,
        RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
  · rcases ite_elim_eq h1 with ⟨hb2, h2⟩ | ⟨_, h2⟩
    · subst hb2; obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [mkAddImm64_all_iff, mkAddImm64_all_iff,
        ← pairStep_effects_iff hq p2 p3 q2 _ next jmp2 jmp3 j2 post]
      dsimp only [PairCand.toDir]
      simp only [ldr_unindexed_all_iff, wr, Reg64s.getRegOrSp_reg64,
        Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne,
        UInt64.toBitVec_ofBitVec, add_imm_offset_eq,
        RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]
    · obtain ⟨⟨hb3, hnd, hnb⟩, h3⟩ := ite_opt_eq_some h2; subst hb3
      obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [mkAddImm64_all_iff, mkAddImm64_all_iff,
        ← pairStep_effects_iff hq p2 p3 q2 _ next jmp2 jmp3 j2 post]
      dsimp only [PairCand.toDir]
      simp only [ldr_unindexed_all_iff, wr, Reg64s.getRegOrSp_reg64,
        getXReg_setRegOrZr_of_noConflict _ _ _ _ hnd,
        getXReg_setRegOrZr_of_noConflict _ _ _ _ hnb,
        Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne,
        UInt64.toBitVec_ofBitVec, add_imm_offset_eq,
        RegOrSp.low.injEq, reduceCtorEq, false_implies, true_and]

public theorem pairStep3_effects_iff {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2))
    [Kraken.Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  delta pairStep3? at h
  cases h1 : pairStep3Idx? d1 d2 d3 with
  | some p =>
    rw [h1] at h; cases Option.some.inj h
    exact pairStep3Idx_effects_iff h1 p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
  | none =>
    rw [h1] at h
    cases h2 : pairStep3Mov? d1 d2 d3 with
    | some p =>
      rw [h2] at h; cases Option.some.inj h
      exact pairStep3Mov_effects_iff h2 p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
    | none =>
      rw [h2] at h
      cases h3 : pairStep3Mem? d1 d2 d3 with
      | some p =>
        rw [h3] at h; cases Option.some.inj h
        exact pairStep3Mem_effects_iff h3 p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
      | none =>
        rw [h3] at h
        exact pairStep3Add_effects_iff h p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post

/-! ## 2. Purity of Paired Directives (`pairStep_isPureDir`, `pairStep3_isPureDir`) -/

public theorem pairStep_isPureDir {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    isPureDir d1 = true ∧ isPureDir d2 = true := by
  delta pairStep? at h
  cases hc1 : pairCand? d1 with
  | none => rw [hc1] at h; exact selfOrrStep_isPureDir h
  | some c1 =>
    rw [hc1] at h
    cases hc2 : pairCand? d2 with
    | none =>
      rw [hc2] at h
      cases c1 with | store w1 | load w1 => cases w1 <;> exact selfOrrStep_isPureDir h
    | some c2 =>
      rw [pairCand_toDir hc1, pairCand_toDir hc2]
      cases c1 <;> cases c2 <;> exact ⟨rfl, rfl⟩

public theorem pairStoreAux_isPureDir {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp) : isPureDir dp = true := by
  delta pairStoreAux? at h
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at h; exact opt_none_ne_some h
  | some p => rcases p with ⟨_, _⟩; rw [ho] at h; cases Option.some.inj h; rfl

public theorem pairLoadAux_isPureDir {w : RegWidth} {r1 r2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairLoadAux? w r1 b1 o1 r2 b2 o2 = some dp) : isPureDir dp = true := by
  delta pairLoadAux? at h
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at h; exact opt_none_ne_some h
  | some p => rcases p with ⟨_, _⟩; rw [ho] at h; cases Option.some.inj h; rfl

public theorem pairCand_isPureDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    isPureDir d = true := by
  rw [pairCand_toDir h]; cases c <;> rfl

public theorem pairStep_dp_isPureDir {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    isPureDir dp = true := by
  delta pairStep? at h
  cases hc1 : pairCand? d1 with
  | none => rw [hc1] at h; exact selfOrrStep_dp_isPureDir h
  | some c1 =>
    rw [hc1] at h
    cases hc2 : pairCand? d2 with
    | none =>
      rw [hc2] at h
      cases c1 with | store w1 | load w1 => cases w1 <;> exact selfOrrStep_dp_isPureDir h
    | some c2 =>
      rw [hc2] at h
      cases c1 <;> cases c2 <;> rename_i w1 _ _ _ w2 _ _ _ <;> cases w1 <;> cases w2 <;>
      first
        | exact pairStoreAux_isPureDir h
        | exact pairLoadAux_isPureDir h
        | exact selfOrrStep_dp_isPureDir h

private theorem pairStep3IdxAux_isPureDir {isStore : Bool} {w : RegWidth} {t1 : RegOrZr w}
    {a1 : AddrExpr} {d2 d3 dp1 dp2 : Directive}
    (h : pairStep3IdxAux? isStore w t1 a1 d2 d3 = some (dp1, dp2)) :
    isPureAddrExpr a1 = true ∧ isPureDir d2 = true ∧ isPureDir d3 = true ∧
    isPureDir dp1 = true ∧ isPureDir dp2 = true := by
  delta pairStep3IdxAux? at h
  cases hi : indexedAddr? a1 with
  | none => rw [hi] at h; exact opt_none_ne_some h
  | some idx =>
    rcases idx with ⟨rb, ri, zext, amt⟩; rw [hi] at h
    have ha := mkIndexedAddr_of_indexedAddr hi; subst ha
    cases hc3 : pairCand? d3 with
    | none => rw [hc3] at h; exact opt_none_ne_some h
    | some c3 =>
      rw [hc3] at h
      obtain ⟨hcond, h'⟩ := ite_opt_eq_some h
      have hd2 := hcond.1; subst hd2
      have hp2 : isPureDir (mkAddIdxX16 rb ri zext amt) = true := by cases zext <;> rfl
      have hp3 := pairCand_isPureDir hc3
      cases c3 with
      | store w3 _ _ _ | load w3 _ _ _ =>
        cases isStore <;> cases w <;> cases w3 <;> try exact opt_none_ne_some h'
        all_goals
          obtain ⟨_, h''⟩ := ite_opt_eq_some h'
          rcases Option.map_eq_some_iff.mp h'' with ⟨q, hq, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨by cases zext <;> rfl, hp2, hp3, hp2, ?_⟩
          first | exact pairStoreAux_isPureDir hq | exact pairLoadAux_isPureDir hq

private theorem pairStep3Add_isPureDir {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Add? d1 d2 d3 = some (dp1, dp2)) :
    isPureDir d1 = true ∧ isPureDir d2 = true ∧ isPureDir d3 = true ∧
    isPureDir dp1 = true ∧ isPureDir dp2 = true := by
  delta pairStep3Add? at h
  cases ha : addImm64? d1 with | none => rw [ha] at h; exact opt_none_ne_some h | some a =>
  rcases a with ⟨rd, rb, imm⟩; rw [ha] at h
  cases hc2 : pairCand? d2 with | none => rw [hc2] at h; exact opt_none_ne_some h | some c2 =>
  rw [hc2] at h
  cases hc3 : pairCand? d3 with | none => rw [hc3] at h; exact opt_none_ne_some h | some c3 =>
  rw [hc3] at h; obtain ⟨_, h⟩ := ite_opt_eq_some h
  have hp1 : isPureDir d1 = true := by rw [addImm64_eq ha]; rfl
  have finish : ∀ {x : Option Directive}, x.map (d1, ·) = some (dp1, dp2) →
      (∀ dp, x = some dp → isPureDir dp = true) →
      isPureDir d1 = true ∧ isPureDir d2 = true ∧ isPureDir d3 = true ∧
      isPureDir dp1 = true ∧ isPureDir dp2 = true := fun hmap hi => by
    obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hp1, pairCand_isPureDir hc2, pairCand_isPureDir hc3, hp1, hi q hq⟩
  cases c2 <;> cases c3 <;> try exact opt_none_ne_some h
  · rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish h (fun _ => pairStep_dp_isPureDir)
    · exact finish (ite_opt_eq_some h).2 (fun _ => pairStep_dp_isPureDir)
  · rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
    · exact finish h (fun _ => pairStep_dp_isPureDir)
    · exact finish (ite_opt_eq_some h).2 (fun _ => pairStep_dp_isPureDir)

public theorem pairStep3_isPureDir {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    isPureDir d1 = true ∧ isPureDir d2 = true ∧ isPureDir d3 = true ∧
    isPureDir dp1 = true ∧ isPureDir dp2 = true := by
  delta pairStep3? at h
  cases h1 : pairStep3Idx? d1 d2 d3 with
  | some p =>
    rw [h1] at h; cases Option.some.inj h
    cases pairStep3Idx_spec h1 with
    | str _ _ _ ha | ldr _ _ _ ha => exact pairStep3IdxAux_isPureDir ha
  | none =>
    rw [h1] at h
    cases h2 : pairStep3Mov? d1 d2 d3 with
    | some p =>
      rw [h2] at h; cases Option.some.inj h
      delta pairStep3Mov? at h2
      cases hc1 : pairCand? d1 with
      | none => rw [hc1] at h2; exact opt_none_ne_some h2
      | some c1 =>
        rw [hc1] at h2
        cases hm : movImmDst? d2 with
        | none =>
          rw [hm] at h2
          cases c1 with
          | store w1 => cases w1 <;> exact opt_none_ne_some h2
          | load => exact opt_none_ne_some h2
        | some d =>
          rw [hm] at h2
          cases hc3 : pairCand? d3 with
          | none =>
            rw [hc3] at h2
            cases c1 with
            | store w1 => cases w1 <;> exact opt_none_ne_some h2
            | load => exact opt_none_ne_some h2
          | some c3 =>
            rw [hc3] at h2
            have hp2 : isPureDir d2 = true := by
              cases d2 with
              | label _ | byteArray _ | word _ _ => exact opt_none_ne_some hm
              | instr ins =>
                rcases ins with ⟨_, op⟩
                induction op with
                | @MOVZ w dst ce _ | @MOVN w dst ce _ =>
                  cases w with | W32 => exact opt_none_ne_some hm | W64 =>
                  rcases dst with ⟨rd⟩
                  cases rd <;> cases ce <;> first | rfl | exact opt_none_ne_some hm
                | @ORR_i w dst rn ce =>
                  cases w with | W32 => exact opt_none_ne_some hm | W64 =>
                  rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩
                  cases rd <;> cases rn0 <;> cases ce <;> first | rfl | exact opt_none_ne_some hm
                | _ =>
                  first
                    | exact opt_none_ne_some hm
                    | (cases ‹RegWidth› <;> exact opt_none_ne_some hm)
            cases c1 <;> cases c3 <;> rename_i w1 _ _ _ w3 _ _ _ <;> cases w1 <;> cases w3 <;>
              try exact opt_none_ne_some h2
            all_goals
              obtain ⟨_, h2⟩ := ite_opt_eq_some h2
              rcases Option.map_eq_some_iff.mp h2 with ⟨q, hq, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨pairCand_isPureDir hc1, hp2, pairCand_isPureDir hc3, hp2,
                pairStoreAux_isPureDir hq⟩
    | none =>
      rw [h2] at h
      cases h3 : pairStep3Mem? d1 d2 d3 with
      | some p =>
        rw [h3] at h; cases Option.some.inj h
        delta pairStep3Mem? at h3
        cases hc1 : pairCand? d1 with
        | none => rw [hc1] at h3; exact opt_none_ne_some h3
        | some c1 =>
          rw [hc1] at h3
          cases hc2 : pairCand? d2 with
          | none =>
            rw [hc2] at h3
            cases c1 with | store w1 | load w1 => cases w1 <;> exact opt_none_ne_some h3
          | some c2 =>
            rw [hc2] at h3
            cases hc3 : pairCand? d3 with
            | none =>
              rw [hc3] at h3
              cases c1 <;> cases c2 <;> rename_i w1 _ _ _ _ _ _ _ <;> cases w1 <;>
                exact opt_none_ne_some h3
            | some c3 =>
              rw [hc3] at h3
              cases c1 <;> cases c2 <;> cases c3 <;> rename_i w1 _ _ _ _ _ _ _ w3 _ _ _ <;>
                cases w1 <;> cases w3 <;> try exact opt_none_ne_some h3
              all_goals
                obtain ⟨_, h3⟩ := ite_opt_eq_some h3
                rcases Option.map_eq_some_iff.mp h3 with ⟨q, hq, heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                refine ⟨pairCand_isPureDir hc1, pairCand_isPureDir hc2, pairCand_isPureDir hc3,
                  pairCand_isPureDir hc2, ?_⟩
                first | exact pairStoreAux_isPureDir hq | exact pairLoadAux_isPureDir hq
      | none =>
        rw [h3] at h
        exact pairStep3Add_isPureDir h

/-! ## 3. Multi-Directive Block Primitives (`interpList`, `aluRW_step`, `otherLoadRW_step`) -/

/-- Sequential interpretation of a list of directives at fixed range `p`. -/
@[expose] public def interpList [Kraken.Labels] : List Directive → MachineData → Std.Rco Int64 →
    (MachineData → Effects) → (Int64 → MachineData → Effects) → Effects
  | [], s, _, next, _ => next s
  | d :: rest, s, p, next, jmp =>
    d.interp s p (fun s' => interpList rest s' p next jmp) jmp

public theorem interpList_all_congr [Kraken.Labels] {ds : List Directive}
    (hp : ∀ d ∈ ds, isPureDir d = true)
    (s : MachineData) (p1 p2 : Std.Rco Int64) (next1 next2 : MachineData → Effects)
    (jmp1 jmp2 : Int64 → MachineData → Effects) (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (interpList ds s p1 next1 jmp1).All P1 ↔ (interpList ds s p2 next2 jmp2).All P2 := by
  induction ds generalizing s with
  | nil => exact hnext s
  | cons d rest ih =>
    exact isPureDir_all_iff (hp d List.mem_cons_self) s p1 p2 _ _ jmp1 jmp2 P1 P2
      fun s' => ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) s'

public theorem interpList_append_all_iff [Kraken.Labels] {xs ys : List Directive}
    (hp : ∀ d ∈ xs, isPureDir d = true) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (P : MachineState → Prop) :
    (interpList (xs ++ ys) s p next jmp).All P ↔
      (interpList xs s p (fun s' => interpList ys s' p next jmp) jmp).All P := by
  induction xs generalizing s with
  | nil => rfl
  | cons d rest ih =>
    exact isPureDir_all_iff (hp d List.mem_cons_self) s p p _ _ jmp jmp P P
      fun s' => ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) s'

public theorem unindexedImm_eq {a : AddrExpr} {b : RegOrSp .W64} {o : Int64}
    (h : unindexedImm? a = some (b, o)) : a = mkUnindexedImm b o := by
  cases a with | mk base off =>
    cases off with
    | reg _ => exact opt_none_ne_some h
    | imm ia =>
      rcases ia with ⟨imm, idx⟩
      cases imm <;> cases idx <;>
        first
          | exact opt_none_ne_some h
          | (rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; rfl)

public theorem pairMemPair_toDir {d : Directive} {pm : PairMemPair} (h : pairMemPair? d = some pm) :
    d = match pm with
      | .stp w s1 s2 b o => .instr ⟨w, .STP s1 s2 (mkUnindexedImm b o)⟩
      | .ldp w r1 r2 b o => .instr ⟨w, .LDP r1 r2 (mkUnindexedImm b o)⟩ := by
  cases d with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some h
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | STP s1 s2 a | LDP s1 s2 a =>
      rcases Option.map_eq_some_iff.mp h with ⟨⟨b, o⟩, hu, heq⟩
      have ha := unindexedImm_eq hu; subst ha; subst heq; rfl
    | _ => exact opt_none_ne_some h

public theorem aluRW_isPureDir {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : aluRW? d = some p) : isPureDir d = true := by
  cases d with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some h
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | ADD_e dst _ rhs | SUB_e dst _ rhs =>
      cases rhs with
      | ext _ => rfl
      | imm im =>
        rcases im with ⟨ce, _⟩
        cases ce <;> try rfl
        all_goals (delta aluRW? extOrImmReads? at h; dsimp only at h
                   cases hr : regOrSpNonSpDst? dst <;> rw [hr] at h <;> exact opt_none_ne_some h)
    | ADDS_e _ _ rhs | SUBS_e _ _ rhs =>
      cases rhs with
      | ext _ => rfl
      | imm im => rcases im with ⟨ce, _⟩; cases ce <;> first | rfl | exact opt_none_ne_some h
    | AND_i _ _ ce | ORR_i _ _ ce | EOR_i _ _ ce =>
      cases ce <;> first | rfl | exact opt_none_ne_some h
    | ANDS_i _ _ ce | MOVZ _ ce _ | MOVN _ ce _ | MOVK _ ce _ =>
      cases ce <;> first | rfl | exact opt_none_ne_some h
    | LDR _ src =>
      cases src with
      | addr _ => exact opt_none_ne_some h
      | lit l =>
        cases l with
        | addr _ => exact opt_none_ne_some h
        | pool lp => rcases lp with ⟨ce⟩; cases ce <;> first | rfl | exact opt_none_ne_some h
    | _ => first | rfl | exact opt_none_ne_some h

public theorem pairMemPair_isPureDir {d : Directive} {p : PairMemPair}
    (h : pairMemPair? d = some p) : isPureDir d = true := by
  rw [pairMemPair_toDir h]; cases p <;> rfl

public theorem pureAddrReads_isPure {a : AddrExpr} {rds : List XRegOrSp}
    (h : pureAddrReads? a = some rds) : isPureAddrExpr a = true := by
  rcases a with ⟨b, off⟩
  cases off with
  | reg _ => rfl
  | imm im =>
    rcases im with ⟨ce, idx⟩
    cases ce <;> cases idx <;> first | rfl | exact opt_none_ne_some h

public theorem otherLoadRW_isPureDir {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : otherLoadRW? d = some p) : isPureDir d = true := by
  cases d with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some h
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | LDRB _ a | LDRSB _ a | LDRH _ a | LDRSH _ a =>
      rcases Option.map_eq_some_iff.mp h with ⟨_, hr, _⟩; exact pureAddrReads_isPure hr
    | LDRSW _ src =>
      cases src with
      | lit _ => exact opt_none_ne_some h
      | addr a => rcases Option.map_eq_some_iff.mp h with ⟨_, hr, _⟩; exact pureAddrReads_isPure hr
    | LDR _ src =>
      cases src with
      | lit _ => exact opt_none_ne_some h
      | addr a =>
        rcases a with ⟨_, off⟩
        cases off with | imm _ => exact opt_none_ne_some h | reg _ => rfl
    | _ => exact opt_none_ne_some h

public theorem isPureMidElem_isPureDir {d : Directive} (h : isPureMidElem d = true) :
    isPureDir d = true := by
  dsimp only [isPureMidElem] at h
  simp only [Bool.or_eq_true, Option.isSome_iff_exists] at h
  rcases h with ((⟨_, ha⟩ | ⟨_, hc⟩) | ⟨_, hp⟩) | ⟨_, ho⟩
  · exact aluRW_isPureDir ha
  · exact pairCand_isPureDir hc
  · exact pairMemPair_isPureDir hp
  · exact otherLoadRW_isPureDir ho

public theorem dirCommutesWithCand_isPureDir {c : PairCand} {d : Directive}
    (h : dirCommutesWithCand c d = true) : isPureDir d = true := by
  delta dirCommutesWithCand at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_isPureDir ha
  | none =>
    rw [ha] at h
    cases hc : pairCand? d with
    | some _ => exact pairCand_isPureDir hc
    | none =>
      rw [hc] at h
      cases hp : pairMemPair? d with
      | some _ => exact pairMemPair_isPureDir hp
      | none =>
        rw [hp] at h
        cases ho : otherLoadRW? d with
        | some _ => exact otherLoadRW_isPureDir ho
        | none => rw [ho] at h; cases c <;> exact bool_false_ne_true h

public theorem dirNoReadReg_isPureDir {d : Directive} {x : XReg}
    (h : dirNoReadReg d x = true) : isPureDir d = true := by
  delta dirNoReadReg at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_isPureDir ha
  | none =>
    rw [ha] at h
    cases hc : pairCand? d with
    | some _ => exact pairCand_isPureDir hc
    | none =>
      rw [hc] at h
      cases hp : pairMemPair? d with
      | some _ => exact pairMemPair_isPureDir hp
      | none =>
        rw [hp] at h
        cases ho : otherLoadRW? d with
        | some _ => exact otherLoadRW_isPureDir ho
        | none => rw [ho] at h; exact bool_false_ne_true h

public theorem dirNoWriteReg_isPureDir {d : Directive} {x : XReg}
    (h : dirNoWriteReg d x = true) : isPureDir d = true := by
  delta dirNoWriteReg at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_isPureDir ha
  | none =>
    rw [ha] at h
    cases hc : pairCand? d with
    | some _ => exact pairCand_isPureDir hc
    | none =>
      rw [hc] at h
      cases hp : pairMemPair? d with
      | some _ => exact pairMemPair_isPureDir hp
      | none =>
        rw [hp] at h
        cases ho : otherLoadRW? d with
        | some _ => exact otherLoadRW_isPureDir ho
        | none => rw [ho] at h; exact bool_false_ne_true h

public theorem dirKillsReg_isPureDir {d : Directive} {x : XReg}
    (h : dirKillsReg d x = true) : isPureDir d = true := by
  delta dirKillsReg at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_isPureDir ha
  | none =>
    rw [ha] at h
    cases hc : pairCand? d with
    | some _ => exact pairCand_isPureDir hc
    | none =>
      rw [hc] at h
      cases ho : otherLoadRW? d with
      | some _ => exact otherLoadRW_isPureDir ho
      | none => rw [ho] at h; exact bool_false_ne_true h

public theorem addIdxExpr_isPureDir {d : Directive}
    {p : XReg × XReg × XReg × Bool × MemExtendAmount} (h : addIdxExpr? d = some p) :
    isPureDir d = true := by
  cases d with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some h
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | @ADD_e w dst src1 rhs =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases src1 with ⟨rs⟩
      cases rd <;> cases rs <;> cases rhs <;> first | rfl | exact opt_none_ne_some h
    | @ADD_s w _ _ _ =>
      cases w with | W32 => exact opt_none_ne_some h | W64 => rfl
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)

public theorem validAnchorElem_isPureDir {xb : XReg} {anchor : Int64} {d : Directive}
    (h : validAnchorElem xb anchor d = true) : isPureDir d = true := by
  delta validAnchorElem at h
  cases hc : pairCand? d with
  | some _ => exact pairCand_isPureDir hc
  | none =>
    rw [hc] at h
    cases ha : aluRW? d with
    | some _ => exact aluRW_isPureDir ha
    | none => rw [ha] at h; exact bool_false_ne_true h

public theorem shiftAnchorDir_isPureDir (ra xb : XReg) (anchor : Int64) {d : Directive}
    (hp : isPureDir d = true) : isPureDir (shiftAnchorDir ra xb anchor d) = true := by
  delta shiftAnchorDir
  cases pairCand? d with
  | none => exact hp
  | some c =>
    cases c with
    | store w src b o =>
      dsimp only
      by_cases hb : (b == .low (.reg xb) .W64) = true
      · rw [ite_eq_left hb]; rfl
      · rw [ite_eq_right hb]; exact hp
    | load w dst b o =>
      dsimp only
      by_cases hb : (b == .low (.reg xb) .W64) = true
      · rw [ite_eq_left hb]; rfl
      · rw [ite_eq_right hb]; exact hp

public theorem pairGapSplit_isPureDir {orig : List Directive} {sink : Bool} {dp : Directive}
    {mid : List Directive} (h : pairGapSplit? orig = some (sink, dp, mid)) :
    isPureDir dp = true ∧ ∀ d ∈ mid, isPureDir d = true := by
  delta pairGapSplit? at h
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases orig with
  | nil => exact opt_none_ne_some h
  | cons a tail =>
    dsimp only at h
    cases hrev : tail.reverse with
    | nil => rw [hrev] at h; exact opt_none_ne_some h
    | cons b midRev =>
      rw [hrev] at h; dsimp only at h
      cases hc1 : pairCand? a with
      | none => rw [hc1] at h; exact opt_none_ne_some h
      | some c1 =>
        rw [hc1] at h
        cases hc2 : pairCand? b with
        | none => rw [hc2] at h; exact opt_none_ne_some h
        | some c2 =>
          rw [hc2] at h
          cases hs : pairStep? a b with
          | none => rw [hs] at h; exact opt_none_ne_some h
          | some dp0 =>
            rw [hs] at h; dsimp only at h
            rcases ite_elim_eq h with ⟨hall, h⟩ | ⟨_, h⟩
            · rcases Prod.mk.inj (Option.some.inj h) with ⟨_, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact ⟨pairStep_dp_isPureDir hs,
                fun x hx => dirCommutesWithCand_isPureDir (List.all_eq_true.mp hall x hx)⟩
            · obtain ⟨hall, h⟩ := ite_some_eq h
              rcases Prod.mk.inj h with ⟨_, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact ⟨pairStep_dp_isPureDir hs,
                fun x hx => dirCommutesWithCand_isPureDir (List.all_eq_true.mp hall x hx)⟩

public theorem pairLocalAux_isPureDir (fuel : Nat) (ds : List Directive)
    (hp : ∀ d ∈ ds, isPureDir d = true) :
    ∀ d ∈ pairLocalAux fuel ds, isPureDir d = true := by
  induction fuel generalizing ds with
  | zero => exact hp
  | succ fuel ih =>
    match ds with
    | [] => intro _ h; exact False.elim (List.not_mem_nil h)
    | [d0] =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h0
      · exact hp _ List.mem_cons_self
      · exact False.elim (List.not_mem_nil h0)
    | d1 :: d2 :: rest =>
      dsimp only [pairLocalAux]
      cases hs : pairStep? d1 d2 with
      | some dp =>
        dsimp only
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hr
        · exact pairStep_dp_isPureDir hs
        · exact ih rest
            (fun x hx => hp x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) d hr
      | none =>
        dsimp only
        cases hfl : findGapLen? (d1 :: d2 :: rest) with
        | none =>
          dsimp only
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hr
          · exact hp _ List.mem_cons_self
          · exact ih (d2 :: rest) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) d hr
        | some len =>
          dsimp only
          by_cases hlen : 3 ≤ len ∧ len ≤ (d1 :: d2 :: rest).length
          · rw [ite_eq_left hlen]
            cases hg : pairGapSplit? ((d1 :: d2 :: rest).take len) with
            | none =>
              dsimp only
              intro d hd
              rcases List.mem_cons.mp hd with rfl | hr
              · exact hp _ List.mem_cons_self
              · exact ih (d2 :: rest) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) d hr
            | some p =>
              rcases p with ⟨sink, dp, mid⟩
              have hgp := pairGapSplit_isPureDir hg
              cases sink <;> dsimp only
              · intro d hd
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with (hm1 | rfl) | hr
                · exact ih mid hgp.2 d hm1
                · exact hgp.1
                · exact ih ((d1 :: d2 :: rest).drop len)
                    (fun x hx => hp x (List.mem_of_mem_drop hx)) d hr
              · intro d hd
                rcases List.mem_cons.mp hd with rfl | hr
                · exact hgp.1
                · exact ih (mid ++ (d1 :: d2 :: rest).drop len)
                    (fun x hx => (List.mem_append.mp hx).elim
                      (fun h1 => hgp.2 x h1) (fun h2 => hp x (List.mem_of_mem_drop h2))) d hr
          · rw [ite_eq_right hlen]
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hr
            · exact hp _ List.mem_cons_self
            · exact ih (d2 :: rest) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) d hr

public theorem pairLocal_isPureDir (ds : List Directive) (hp : ∀ d ∈ ds, isPureDir d = true) :
    ∀ d ∈ pairLocal ds, isPureDir d = true :=
  pairLocalAux_isPureDir ds.length ds hp

public theorem pairLocal2_isPureDir (ds : List Directive) (hp : ∀ d ∈ ds, isPureDir d = true) :
    ∀ d ∈ pairLocal2 ds, isPureDir d = true :=
  pairLocal_isPureDir (pairLocal ds) (pairLocal_isPureDir ds hp)

/-! ### Pure ALU & Register-Effect Helpers (`AluStepSpec`, `aluRW_step`) -/

public theorem reg64s_ext {r1 r2 : Reg64s} (hsp : r1.SP = r2.SP)
    (hx : ∀ r : XReg, r1.getXReg r = r2.getXReg r) : r1 = r2 := by
  cases r1; cases r2
  simp only [Reg64s.mk.injEq]
  exact ⟨hx .X0, hx .X1, hx .X2, hx .X3, hx .X4, hx .X5, hx .X6, hx .X7,
    hx .X8, hx .X9, hx .X10, hx .X11, hx .X12, hx .X13, hx .X14, hx .X15,
    hx .X16, hx .X17, hx .X18, hx .X19, hx .X20, hx .X21, hx .X22, hx .X23,
    hx .X24, hx .X25, hx .X26, hx .X27, hx .X28, hx .X29, hx .X30, hsp⟩

public theorem not_mem_of_contains_xregOrSp_false {rds : List XRegOrSp} {x : XRegOrSp}
    (h : rds.contains x = false) : x ∉ rds := by
  induction rds with
  | nil => simp
  | cons a rest ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff] at h
    intro hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · have : (x == x) = true := by
        cases x with | SP => rfl | reg xr => cases xr <;> rfl
      simp [this] at h
    · exact ih h.2 hmem

public theorem getRegOrSp64_setXReg_of_ne (regs : Reg64s) (r : XRegOrSp) (d : XReg)
    (v : BitVec 64) (hne : r ≠ .reg d) :
    (regs.setXReg d v).getRegOrSp64 r = regs.getRegOrSp64 r := by
  cases r with
  | SP => simp [Reg64s.getRegOrSp64, Reg64s.SP_setXReg]
  | reg x =>
    have hne' : d ≠ x := fun e => hne (e ▸ rfl)
    simp [Reg64s.getRegOrSp64, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne']

public theorem getRegOrZr_setRegOrZr_of_noConflict {w1 w2 : RegWidth} (regs : Reg64s)
    (r1 : RegOrZr w1) (r2 : RegOrZr w2) (v : w1.type)
    (hnc : regOrZrConflictsReg r1 r2 = false) :
    (regs.setRegOrZr r1 v).getRegOrZr r2 = regs.getRegOrZr r2 := by
  rcases r1 with ⟨x1, _⟩; rcases r2 with ⟨x2, _⟩
  cases x1 with
  | XZR => cases w1 <;> rfl
  | reg a =>
    cases x2 with
    | XZR => cases w2 <;> rfl
    | reg b =>
      have hab : a ≠ b := of_decide_eq_false hnc
      cases w1 <;> cases w2 <;>
        simp [Reg64s.getRegOrZr_reg64, Reg64s.getRegOrZr_reg32,
          Reg64s.setRegOrZr_reg64, Reg64s.setRegOrZr_reg32,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hab]

private theorem getRegOrSp_congr {w : RegWidth} {r1 r2 : Reg64s} (x : RegOrSp w)
    (h : ∀ r ∈ regOrSpReads x, r1.getRegOrSp64 r = r2.getRegOrSp64 r) :
    r1.getRegOrSp x = r2.getRegOrSp x := by
  rcases x with ⟨b, _⟩
  have hb := h b List.mem_cons_self
  dsimp only [Reg64s.getRegOrSp, RegOrSp.base]; rw [hb]

private theorem getRegOrZr_congr {w : RegWidth} {r1 r2 : Reg64s} (x : RegOrZr w)
    (h : ∀ r ∈ regOrZrReads x, r1.getRegOrSp64 r = r2.getRegOrSp64 r) :
    r1.getRegOrZr x = r2.getRegOrZr x := by
  rcases x with ⟨b, _⟩
  cases b with
  | XZR => rfl
  | reg rx =>
    have hb := h (.reg rx) List.mem_cons_self
    dsimp only [Reg64s.getRegOrSp64] at hb
    dsimp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base]; rw [hb]

private theorem extOrImm_congr {w : RegWidth} {e : ExtOrImmReg} {rds : List XRegOrSp}
    (he : extOrImmReads? e = some rds) [Kraken.Labels] {r1 r2 : Reg64s} (p1 p2 : Std.Rco Int64)
    (h : ∀ r ∈ rds, r1.getRegOrSp64 r = r2.getRegOrSp64 r) :
    e.interp (w := w) r1 p1 = e.interp (w := w) r2 p2 := by
  cases e with
  | imm im => rcases im with ⟨ce, _⟩; cases ce <;> first | rfl | exact opt_none_ne_some he
  | ext ex =>
    rcases ex with ⟨⟨_, rx⟩, _⟩
    cases Option.some.inj he
    rcases rx with ⟨bx, _⟩
    cases bx with
    | XZR => rfl
    | reg xr =>
      have hb := h (.reg xr) List.mem_cons_self
      dsimp only [Reg64s.getRegOrSp64] at hb
      dsimp only [ExtOrImmReg.interp, ExtRegExpr.interp, Reg64s.getRegOrZr64, RegOrZr.base]
      rw [hb]

private theorem shiftReg_congr {w : RegWidth} (sr : ShiftRegExpr w)
    {r1 r2 : Reg64s} (p1 p2 : Std.Rco Int64)
    (h : ∀ r ∈ regOrZrReads sr.reg, r1.getRegOrSp64 r = r2.getRegOrSp64 r) :
    sr.interp r1 p1 = sr.interp r2 p2 := by
  dsimp only [ShiftRegExpr.interp]; rw [getRegOrZr_congr sr.reg h]

private theorem setRegOrSp_of_nonSpDst {w : RegWidth} {dst : RegOrSp w} {rd : XReg}
    (h : regOrSpNonSpDst? dst = some rd) (v : w.type) :
    ∃ v64 : BitVec 64, ∀ regs : Reg64s, regs.setRegOrSp dst v = regs.setXReg rd v64 := by
  rcases dst with ⟨b, _⟩
  cases b with
  | SP => exact opt_none_ne_some h
  | reg rx =>
    cases Option.some.inj h
    cases w with | W64 => exact ⟨v, fun _ => rfl⟩ | W32 => exact ⟨v.zeroExtend 64, fun _ => rfl⟩

private theorem setRegOrZr_to_opt {w : RegWidth} (dst : RegOrZr w) (v : w.type) :
    match regOrZrXReg? dst with
    | some rd => ∃ v64 : BitVec 64, ∀ regs : Reg64s, regs.setRegOrZr dst v = regs.setXReg rd v64
    | none => ∀ regs : Reg64s, regs.setRegOrZr dst v = regs := by
  rcases dst with ⟨b, _⟩
  cases b with
  | XZR => intro regs; cases w <;> rfl
  | reg rx =>
    cases w with | W64 => exact ⟨v, fun _ => rfl⟩ | W32 => exact ⟨v.zeroExtend 64, fun _ => rfl⟩

/-- Semantic specification of any pure ALU/pool instruction matched by `aluRW?`. -/
public structure AluStepSpec (d : Directive) (rds : List XRegOrSp) (wr? : Option XReg) where
  step : MachineData → MachineData
  interp_iff : ∀ [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop),
    (d.interp s p next jmp).All post ↔ (next (step s)).All post
  dmem_eq : ∀ s, (step s).dmem = s.dmem
  dmem_upd : ∀ s m, step { s with dmem := m } = { step s with dmem := m }
  sp_eq : ∀ s, (step s).regs.SP = s.regs.SP
  other_reg : ∀ s r, wr? ≠ some r → (step s).regs.getXReg r = s.regs.getXReg r
  congr : ∀ s1 s2, s1.status = s2.status →
    (∀ r ∈ rds, s1.regs.getRegOrSp64 r = s2.regs.getRegOrSp64 r) →
    (step s1).status = (step s2).status ∧
    (∀ r, wr? = some r → (step s1).regs.getXReg r = (step s2).regs.getXReg r)

private def aluEffData (s : MachineData) : Effects → MachineData
  | .done ms => ms.data
  | .require_exec_access _ ok => match ok () with | .done ms => ms.data | _ => s
  | _ => s

private def aluStep (d : Directive) (s : MachineData) : MachineData :=
  letI : Kraken.Labels := { label? := fun _ => some 0 }
  aluEffData s (d.interp s ⟨0, 0⟩ (fun s' => .done ⟨s', 0⟩) (fun _ s' => .done ⟨s', 0⟩))

private theorem other_reg_setRegOrZr {w : RegWidth} (dst : RegOrZr w) (v : w.type)
    (regs : Reg64s) (r : XReg) (hne : regOrZrXReg? dst ≠ some r) :
    (regs.setRegOrZr dst v).getXReg r = regs.getXReg r := by
  have hopt := setRegOrZr_to_opt dst v
  cases hxr : regOrZrXReg? dst with
  | none => rw [hxr] at hopt; rw [hopt]
  | some rd =>
    rw [hxr] at hopt hne; obtain ⟨v64, hv⟩ := hopt; rw [hv]
    exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ (fun e => hne (e ▸ rfl))

private theorem getXReg_setRegOrZr_eq {w : RegWidth} (dst : RegOrZr w) {r : XReg}
    (hr : regOrZrXReg? dst = some r) (r1 r2 : Reg64s) {v1 v2 : w.type} (hv : v1 = v2) :
    (r1.setRegOrZr dst v1).getXReg r = (r2.setRegOrZr dst v2).getXReg r := by
  subst hv
  have hopt := setRegOrZr_to_opt dst v1
  rw [hr] at hopt; obtain ⟨v64, hset⟩ := hopt
  rw [hset r1, hset r2, Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_same]

private theorem sp_setRegOrSp_of_nonSp {w : RegWidth} {dst : RegOrSp w} {rd : XReg}
    (hd : regOrSpNonSpDst? dst = some rd) (v : w.type) (regs : Reg64s) :
    (regs.setRegOrSp dst v).SP = regs.SP := by
  obtain ⟨_, hset⟩ := setRegOrSp_of_nonSpDst hd v
  rw [hset, Reg64s.SP_setXReg]

private theorem other_reg_setRegOrSp_of_nonSp {w : RegWidth} {dst : RegOrSp w} {rd : XReg}
    (hd : regOrSpNonSpDst? dst = some rd) (v : w.type) (regs : Reg64s) (r : XReg)
    (hne : some rd ≠ some r) : (regs.setRegOrSp dst v).getXReg r = regs.getXReg r := by
  obtain ⟨_, hset⟩ := setRegOrSp_of_nonSpDst hd v
  rw [hset]; exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ (fun e => hne (e ▸ rfl))

private theorem getXReg_setRegOrSp_eq_of_nonSp {w : RegWidth} {dst : RegOrSp w} {rd r : XReg}
    (hd : regOrSpNonSpDst? dst = some rd) (hr : some rd = some r) (r1 r2 : Reg64s)
    {v1 v2 : w.type} (hv : v1 = v2) :
    (r1.setRegOrSp dst v1).getXReg r = (r2.setRegOrSp dst v2).getXReg r := by
  cases hr; subst hv
  obtain ⟨_, hset⟩ := setRegOrSp_of_nonSpDst hd v1
  rw [hset r1, hset r2, Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_same]

private theorem mkAlu {d : Directive} {rds : List XRegOrSp} {wr? : Option XReg}
    (h1 : ∀ [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
      (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (post : MachineState → Prop),
      (d.interp s p next jmp).All post ↔ (next (aluStep d s)).All post)
    (h2 : ∀ s, (aluStep d s).dmem = s.dmem)
    (h3 : ∀ s m, aluStep d { s with dmem := m } = { aluStep d s with dmem := m })
    (h4 : ∀ s, (aluStep d s).regs.SP = s.regs.SP)
    (h5 : ∀ s r, wr? ≠ some r → (aluStep d s).regs.getXReg r = s.regs.getXReg r)
    (h6 : ∀ s1 s2, s1.status = s2.status →
      (∀ r ∈ rds, s1.regs.getRegOrSp64 r = s2.regs.getRegOrSp64 r) →
      (aluStep d s1).status = (aluStep d s2).status ∧
      (∀ r, wr? = some r → (aluStep d s1).regs.getXReg r = (aluStep d s2).regs.getXReg r)) :
    Nonempty (AluStepSpec d rds wr?) :=
  ⟨⟨aluStep d, h1, h2, h3, h4, h5, h6⟩⟩

local macro "dsimp_alu_step" : tactic =>
  `(tactic| (
    dsimp only [aluStep, _root_.Directive.interp, Instr.interp]
    dsimp_op_interp
    try dsimp only [aluEffData, MachineData.setRegOrSp, MachineData.setRegOrZr]))

public theorem aluRW_step {d : Directive} {rds : List XRegOrSp} {wr? : Option XReg}
    (h : aluRW? d = some (rds, wr?)) : Nonempty (AluStepSpec d rds wr?) := by
  have hr_l : ∀ {a b : List XRegOrSp} {r1 r2 : Reg64s},
      (∀ r ∈ a ++ b, r1.getRegOrSp64 r = r2.getRegOrSp64 r) →
      ∀ r ∈ a, r1.getRegOrSp64 r = r2.getRegOrSp64 r :=
    fun h r hr => h r (List.mem_append_left _ hr)
  have hr_r : ∀ {a b : List XRegOrSp} {r1 r2 : Reg64s},
      (∀ r ∈ a ++ b, r1.getRegOrSp64 r = r2.getRegOrSp64 r) →
      ∀ r ∈ b, r1.getRegOrSp64 r = r2.getRegOrSp64 r :=
    fun h r hr => h r (List.mem_append_right _ hr)
  cases d with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some h
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | @ADD_e w dst rn rhs | @SUB_e w dst rn rhs =>
      delta aluRW? at h; dsimp only at h
      cases hd : regOrSpNonSpDst? dst with
      | none => rw [hd] at h; exact opt_none_ne_some h
      | some rd =>
        rw [hd] at h
        cases he : extOrImmReads? rhs with
        | none => rw [he] at h; exact opt_none_ne_some h
        | some r2 =>
          rw [he] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
          have hpR : isPureExtOrImm rhs = true := by
            cases rhs with
            | ext _ => rfl
            | imm im => rcases im with ⟨ce, _⟩; cases ce <;> first | rfl | exact opt_none_ne_some he
          exact mkAlu
            (fun s p next jmp post => by
              dsimp_alu_step
              simp only [Kraken.Effects.All]
              rw [isPureExtOrImm_interp_labels _ { label? := fun _ => some 0 } hpR s.regs p ⟨0, 0⟩])
            (fun _ => rfl) (fun _ _ => rfl)
            (fun s => sp_setRegOrSp_of_nonSp hd _ s.regs)
            (fun s r hne => other_reg_setRegOrSp_of_nonSp hd _ s.regs r hne)
            (fun s1 s2 hst hreg => ⟨hst, fun r hr => by
              dsimp_alu_step
              refine getXReg_setRegOrSp_eq_of_nonSp hd hr s1.regs s2.regs ?_
              rw [getRegOrSp_congr rn (hr_l hreg),
                @extOrImm_congr w rhs _ he { label? := fun _ => some 0 }
                  s1.regs s2.regs ⟨0, 0⟩ ⟨0, 0⟩ (hr_r hreg)]⟩)
    | @ADDS_e w dst rn rhs | @SUBS_e w dst rn rhs =>
      delta aluRW? at h; dsimp only at h
      cases he : extOrImmReads? rhs with
      | none => rw [he] at h; exact opt_none_ne_some h
      | some r2 =>
        rw [he] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
        have hpR : isPureExtOrImm rhs = true := by
          cases rhs with
          | ext _ => rfl
          | imm im => rcases im with ⟨ce, _⟩; cases ce <;> first | rfl | exact opt_none_ne_some he
        exact mkAlu
          (fun s p next jmp post => by
            dsimp_alu_step
            simp only [Kraken.Effects.All]
            rw [isPureExtOrImm_interp_labels _ { label? := fun _ => some 0 } hpR s.regs p ⟨0, 0⟩])
          (fun _ => rfl) (fun _ _ => rfl)
          (fun s => sp_setRegOrZr s.regs dst _)
          (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
          (fun s1 s2 _ hreg => by
            have h1 := getRegOrSp_congr rn (hr_l hreg)
            have h2 := @extOrImm_congr w rhs _ he { label? := fun _ => some 0 }
              s1.regs s2.regs ⟨0, 0⟩ ⟨0, 0⟩ (hr_r hreg)
            refine ⟨by dsimp_alu_step; simp only [h1, h2], fun r hr => by
              dsimp_alu_step
              refine getXReg_setRegOrZr_eq dst hr s1.regs s2.regs ?_
              simp only [h1, h2]⟩)
    | ADD_s dst rn sr | SUB_s dst rn sr | AND_s dst rn sr | ORR_s dst rn sr | ORN_s dst rn sr
    | EOR_s dst rn sr | BIC_s dst rn sr | EON_s dst rn sr =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun s1 s2 hst hreg => ⟨hst, fun r hr => by
          dsimp_alu_step
          refine getXReg_setRegOrZr_eq dst hr s1.regs s2.regs ?_
          have h1 := getRegOrZr_congr rn (hr_l hreg)
          have h2 := shiftReg_congr sr ⟨0, 0⟩ ⟨0, 0⟩ (hr_r hreg)
          simp only [h1, h2]⟩)
    | ADDS_s dst rn sr | SUBS_s dst rn sr | ANDS_s dst rn sr | BICS_s dst rn sr =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun s1 s2 _ hreg => by
          have h1 := getRegOrZr_congr rn (hr_l hreg)
          have h2 := shiftReg_congr sr ⟨0, 0⟩ ⟨0, 0⟩ (hr_r hreg)
          refine ⟨by dsimp_alu_step; simp only [h1, h2], fun r hr => by
            dsimp_alu_step
            refine getXReg_setRegOrZr_eq dst hr s1.regs s2.regs ?_
            simp only [h1, h2]⟩)
    | AND_i dst rn ce | ORR_i dst rn ce | EOR_i dst rn ce =>
      cases ce <;> try exact opt_none_ne_some h
      delta aluRW? at h; dsimp only at h
      cases hd : regOrSpNonSpDst? dst with
      | none => rw [hd] at h; exact opt_none_ne_some h
      | some rd =>
        rw [hd] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
        exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
          (fun s => sp_setRegOrSp_of_nonSp hd _ s.regs)
          (fun s r hne => other_reg_setRegOrSp_of_nonSp hd _ s.regs r hne)
          (fun s1 s2 hst hreg => ⟨hst, fun r hr => by
            dsimp_alu_step
            refine getXReg_setRegOrSp_eq_of_nonSp hd hr s1.regs s2.regs ?_
            simp only [getRegOrZr_congr rn hreg]⟩)
    | ANDS_i dst rn ce =>
      cases ce <;> try exact opt_none_ne_some h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun s1 s2 _ hreg => by
          have h1 := getRegOrZr_congr rn hreg
          refine ⟨by dsimp_alu_step; simp only [h1], fun r hr => by
            dsimp_alu_step
            refine getXReg_setRegOrZr_eq dst hr s1.regs s2.regs ?_
            simp only [h1]⟩)
    | MOVZ dst ce _ | MOVN dst ce _ =>
      cases ce <;> try exact opt_none_ne_some h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun s1 s2 hst _ => ⟨hst, fun r hr => getXReg_setRegOrZr_eq dst hr s1.regs s2.regs rfl⟩)
    | MOVK dst ce _ =>
      cases ce <;> try exact opt_none_ne_some h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun s1 s2 hst hreg => ⟨hst, fun r hr => by
          dsimp_alu_step
          refine getXReg_setRegOrZr_eq dst hr s1.regs s2.regs ?_
          simp only [getRegOrZr_congr dst hreg]⟩)
    | UBFM dst src _ _ | SBFM dst src _ _ | CLZ dst src | CLS dst src | RBIT dst src
    | REV dst src | REV16 dst src | REV32 dst src =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun s1 s2 hst hreg => ⟨hst, fun r hr => by
          dsimp_alu_step
          refine getXReg_setRegOrZr_eq dst hr s1.regs s2.regs ?_
          simp only [getRegOrZr_congr src hreg]⟩)
    | EXTR dst s1 s2 _ | LSLV dst s1 s2 | LSRV dst s1 s2 | ASRV dst s1 s2 | RORV dst s1 s2
    | SDIV dst s1 s2 | UDIV dst s1 s2 | ADC dst s1 s2 | SBC dst s1 s2
    | SMULH dst s1 s2 | UMULH dst s1 s2
    | CSEL dst s1 s2 _ | CSINC dst s1 s2 _ | CSINV dst s1 s2 _ | CSNEG dst s1 s2 _ =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun m1 m2 hst hreg => ⟨hst, fun r hr => by
          dsimp_alu_step
          refine getXReg_setRegOrZr_eq dst hr m1.regs m2.regs ?_
          have h1 := getRegOrZr_congr s1 (hr_l hreg)
          have h2 := getRegOrZr_congr s2 (hr_r hreg)
          simp only [h1, h2, hst]⟩)
    | ADCS dst s1 s2 | SBCS dst s1 s2 =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun m1 m2 hst hreg => by
          have h1 := getRegOrZr_congr s1 (hr_l hreg)
          have h2 := getRegOrZr_congr s2 (hr_r hreg)
          refine ⟨by dsimp_alu_step; simp only [h1, h2, hst], fun r hr => by
            dsimp_alu_step
            refine getXReg_setRegOrZr_eq dst hr m1.regs m2.regs ?_
            simp only [h1, h2, hst]⟩)
    | MADD dst s1 s2 s3 | MSUB dst s1 s2 s3
    | SMADDL dst s1 s2 s3 | UMADDL dst s1 s2 s3 | SMSUBL dst s1 s2 s3 | UMSUBL dst s1 s2 s3 =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun s => sp_setRegOrZr s.regs dst _)
        (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
        (fun m1 m2 hst hreg => ⟨hst, fun r hr => by
          dsimp_alu_step
          refine getXReg_setRegOrZr_eq dst hr m1.regs m2.regs ?_
          have h1 := getRegOrZr_congr s1 (hr_l (hr_l hreg))
          have h2 := getRegOrZr_congr s2 (hr_r (hr_l hreg))
          have h3 := getRegOrZr_congr s3 (hr_r hreg)
          simp only [h1, h2, h3]⟩)
    | CCMP_reg s1 s2 _ _ | CCMN_reg s1 s2 _ _ =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) (fun _ _ _ => rfl)
        (fun m1 m2 hst hreg => ⟨by
          dsimp_alu_step
          have h1 := getRegOrZr_congr s1 (hr_l hreg)
          have h2 := getRegOrZr_congr s2 (hr_r hreg)
          simp only [h1, h2, hst], fun _ hr => opt_none_ne_some hr⟩)
    | CCMP_imm s1 _ _ _ | CCMN_imm s1 _ _ _ =>
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) (fun _ _ _ => rfl)
        (fun m1 m2 hst hreg => ⟨by
          dsimp_alu_step
          simp only [getRegOrZr_congr s1 hreg, hst], fun _ hr => opt_none_ne_some hr⟩)
    | LDR dst src =>
      cases src with
      | addr _ => exact opt_none_ne_some h
      | lit l =>
        cases l with
        | addr _ => exact opt_none_ne_some h
        | pool lp =>
          rcases lp with ⟨ce⟩; cases ce <;> try exact opt_none_ne_some h
          rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
          exact mkAlu (fun _ _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl)
            (fun s => sp_setRegOrZr s.regs dst _)
            (fun s r hne => other_reg_setRegOrZr dst _ s.regs r hne)
            (fun m1 m2 hst _ => ⟨hst, fun r hr =>
              getXReg_setRegOrZr_eq dst hr m1.regs m2.regs rfl⟩)
    | _ => exact opt_none_ne_some h

public theorem aluSpec_comm_setXReg {d : Directive} {rds : List XRegOrSp} {wr? : Option XReg}
    (sp : AluStepSpec d rds wr?) (s : MachineData) (x : XReg) (v : BitVec 64)
    (hnr : rds.contains (.reg x) = false) (hnw : wr? ≠ some x) :
    sp.step (wr s x v) = wr (sp.step s) x v := by
  have hregs : ∀ r ∈ rds, (wr s x v).regs.getRegOrSp64 r = s.regs.getRegOrSp64 r := by
    intro r hr
    have hne : r ≠ .reg x := fun he => not_mem_of_contains_xregOrSp_false hnr (he ▸ hr)
    exact getRegOrSp64_setXReg_of_ne s.regs r x v hne
  obtain ⟨hst, hwr⟩ := sp.congr (wr s x v) s rfl hregs
  have hsp_eq : (sp.step (wr s x v)).regs.SP = (wr (sp.step s) x v).regs.SP := by
    rw [sp.sp_eq, Reg64s.SP_setXReg, Reg64s.SP_setXReg, sp.sp_eq]
  have hdmem : (sp.step (wr s x v)).dmem = (wr (sp.step s) x v).dmem := by
    rw [sp.dmem_eq]; exact (sp.dmem_eq s).symm
  have hst' : (sp.step (wr s x v)).status = (wr (sp.step s) x v).status := hst
  have hx : ∀ r : XReg,
      (sp.step (wr s x v)).regs.getXReg r = (wr (sp.step s) x v).regs.getXReg r := by
    intro r
    by_cases hrx : r = x
    · subst hrx
      rw [sp.other_reg _ _ hnw, Reg64s.getXReg_setXReg_same, Reg64s.getXReg_setXReg_same]
    · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ (Ne.symm hrx)]
      by_cases hrw : wr? = some r
      · exact hwr r hrw
      · rw [sp.other_reg _ _ hrw, sp.other_reg _ _ hrw,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ (Ne.symm hrx)]
  rcases h1 : sp.step (wr s x v) with ⟨regs1, st1, m1⟩
  rcases h2 : wr (sp.step s) x v with ⟨regs2, st2, m2⟩
  rw [h1, h2] at hst' hsp_eq hdmem hx; dsimp only at hst' hsp_eq hdmem hx
  subst hst'; subst hdmem; congr 1; exact reg64s_ext hsp_eq hx

public theorem aluSpec_kill_setXReg {d : Directive} {rds : List XRegOrSp} {wr? : Option XReg}
    (sp : AluStepSpec d rds wr?) (s : MachineData) (x : XReg) (v : BitVec 64)
    (hnr : rds.contains (.reg x) = false) (hw : wr? = some x) :
    sp.step (wr s x v) = sp.step s := by
  have hregs : ∀ r ∈ rds, (wr s x v).regs.getRegOrSp64 r = s.regs.getRegOrSp64 r := by
    intro r hr
    have hne : r ≠ .reg x := fun he => not_mem_of_contains_xregOrSp_false hnr (he ▸ hr)
    exact getRegOrSp64_setXReg_of_ne s.regs r x v hne
  obtain ⟨hst, hwr⟩ := sp.congr (wr s x v) s rfl hregs
  have hsp_eq : (sp.step (wr s x v)).regs.SP = (sp.step s).regs.SP := by
    rw [sp.sp_eq, sp.sp_eq, Reg64s.SP_setXReg]
  have hdmem : (sp.step (wr s x v)).dmem = (sp.step s).dmem := by
    rw [sp.dmem_eq, sp.dmem_eq]
  have hx : ∀ r : XReg, (sp.step (wr s x v)).regs.getXReg r = (sp.step s).regs.getXReg r := by
    intro r
    by_cases hrx : r = x
    · subst hrx; exact hwr r hw
    · have hnw : wr? ≠ some r := by rw [hw]; exact fun e => hrx (Option.some.inj e).symm
      rw [sp.other_reg _ _ hnw, sp.other_reg _ _ hnw,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ (Ne.symm hrx)]
  rcases h1 : sp.step (wr s x v) with ⟨regs1, st1, m1⟩
  rcases h2 : sp.step s with ⟨regs2, st2, m2⟩
  rw [h1, h2] at hst hsp_eq hdmem hx; dsimp only at hst hsp_eq hdmem hx
  subst hst; subst hdmem; congr 1; exact reg64s_ext hsp_eq hx

public theorem aluSpec_getRegOrSp {d : Directive} {rds : List XRegOrSp} {wr? : Option XReg}
    (sp : AluStepSpec d rds wr?) (s : MachineData) (b : RegOrSp .W64)
    (hnc : optXRegConflictsBase wr? b = false) :
    (sp.step s).regs.getRegOrSp b = s.regs.getRegOrSp b := by
  rcases b with ⟨y, _⟩
  cases y with
  | SP => simp [Reg64s.getRegOrSp_sp64, sp.sp_eq]
  | reg ry =>
    have hne : wr? ≠ some ry := by
      cases wr? with
      | none => exact fun e => nomatch e
      | some rx => exact fun he => of_decide_eq_false hnc (Option.some.inj he)
    simp [Reg64s.getRegOrSp_reg64, sp.other_reg s ry hne]

public theorem aluSpec_getRegOrZr {w : RegWidth} {d : Directive} {rds : List XRegOrSp}
    {wr? : Option XReg} (sp : AluStepSpec d rds wr?) (s : MachineData) (r : RegOrZr w)
    (hnc : optXRegConflictsZr wr? r = false) :
    (sp.step s).regs.getRegOrZr r = s.regs.getRegOrZr r := by
  rcases r with ⟨y, _⟩
  cases y with
  | XZR => cases w <;> rfl
  | reg ry =>
    have hne : wr? ≠ some ry := by
      cases wr? with
      | none => exact fun e => nomatch e
      | some rx => exact fun he => of_decide_eq_false hnc (Option.some.inj he)
    cases w <;> simp [Reg64s.getRegOrZr_reg64, Reg64s.getRegOrZr_reg32, sp.other_reg s ry hne]

public theorem aluSpec_comm_setRegOrZr {w : RegWidth} {d : Directive} {rds : List XRegOrSp}
    {wr? : Option XReg} (sp : AluStepSpec d rds wr?) (s : MachineData) (dst : RegOrZr w)
    (v : w.type) (hnr : zrInReads dst rds = false) (hnw : optXRegConflictsZr wr? dst = false) :
    sp.step { s with regs := s.regs.setRegOrZr dst v } =
      { sp.step s with regs := (sp.step s).regs.setRegOrZr dst v } := by
  rcases dst with ⟨y, _⟩
  cases y with
  | XZR => cases w <;> rfl
  | reg rx =>
    have hnw' : wr? ≠ some rx := by
      cases wr? with
      | none => exact fun e => nomatch e
      | some rz => exact fun he => of_decide_eq_false hnw (Option.some.inj he)
    cases w with
    | W64 => exact aluSpec_comm_setXReg sp s rx v hnr hnw'
    | W32 => exact aluSpec_comm_setXReg sp s rx (v.zeroExtend 64) hnr hnw'

/-! ### `LDP`/`STP` & `otherLoadRW?` Helpers -/

public theorem stp_unindexed_all_iff [Kraken.Labels] {w : RegWidth} (s1 s2 : RegOrZr w)
    (b : RegOrSp .W64) (o : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.STP s1 s2 (mkUnindexedImm b o)))) s p next jmp).All
      post ↔
    (b = .low .SP .W64 → (s.regs.SP.toBitVec % 16#64 != 0#64) = false) ∧
    (∃ i, Mem.loadInt s.dmem (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
      (w : MemWidth).bytes = some i) ∧
    (∃ i, Mem.loadInt (Mem.storeInt s.dmem
        (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
        (w : MemWidth).bytes (s.regs.getRegOrZr s1).toInt)
      (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt) + w.bytesv)
      (w : MemWidth).bytes = some i) ∧
    (next { s with dmem := (Mem.storeInt (Mem.storeInt s.dmem
        (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
        (w : MemWidth).bytes (s.regs.getRegOrZr s1).toInt)
        (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt) + w.bytesv)
        (w : MemWidth).bytes (s.regs.getRegOrZr s2).toInt) }).All post := by
  dsimp only [_root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  simp only [addrEval_mkUnindexedImm, checkSP_all_eq, storeAll_iff, Kraken.Effects.All]

public theorem ldp_unindexed_all_iff [Kraken.Labels] {w : RegWidth} (r1 r2 : RegOrZr w)
    (b : RegOrSp .W64) (o : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.LDP r1 r2 (mkUnindexedImm b o)))) s p next jmp).All
      post ↔
    (b = .low .SP .W64 → (s.regs.SP.toBitVec % 16#64 != 0#64) = false) ∧
    ∃ i1, Mem.loadInt s.dmem (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt))
      (w : MemWidth).bytes = some i1 ∧
    ∃ i2, Mem.loadInt s.dmem
      (BitVec.ofInt 64 ((s.regs.getRegOrSp b).signed + o.toInt) + w.bytesv)
      (w : MemWidth).bytes = some i2 ∧
    (next { s with regs :=
        ((s.regs.setRegOrZr r1 (.ofInt (w : MemWidth).bits i1)).setRegOrZr r2
          (.ofInt (w : MemWidth).bits i2)) }).All post := by
  dsimp only [_root_.Directive.interp, Instr.interp]
  dsimp_op_interp
  dsimp only [MachineData.setRegOrZr]
  simp only [addrEval_mkUnindexedImm, checkSP_all_eq, loadAll_iff, Kraken.Effects.All]

/-- Semantic specification of any pure non-pair load matched by `otherLoadRW?`. -/
public structure OtherLoadSpec (d : Directive) (rds : List XRegOrSp) (wr? : Option XReg) where
  checkSp : Reg64s → Prop
  addrFn : Reg64s → BitVec 64
  mw : MemWidth
  valFn : mw.type → BitVec 64
  interp_iff : ∀ [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop),
    (d.interp s p next jmp).All post ↔
      checkSp s.regs ∧
      ∃ i, Mem.loadInt s.dmem (addrFn s.regs) mw.bytes = some i ∧
        (next (match wr? with
          | some rd => wr s rd (valFn (.ofInt mw.bits i))
          | none => s)).All post
  sp_dep : ∀ r1 r2, r1.SP = r2.SP → (checkSp r1 ↔ checkSp r2)
  addr_congr : ∀ r1 r2, (∀ r ∈ rds, r1.getRegOrSp64 r = r2.getRegOrSp64 r) →
    addrFn r1 = addrFn r2

private theorem addrExpr_pure_eval {a : AddrExpr} {rds : List XRegOrSp}
    (h : pureAddrReads? a = some rds) :
    ∃ (addrFn : Reg64s → BitVec 64),
      (∀ [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64), a.eval s p = (addrFn s.regs, s)) ∧
      (∀ r1 r2, (∀ r ∈ rds, r1.getRegOrSp64 r = r2.getRegOrSp64 r) → addrFn r1 = addrFn r2) := by
  rcases a with ⟨b, off⟩
  cases off with
  | imm im =>
    rcases im with ⟨ce, idx⟩
    cases ce <;> cases idx <;> try exact opt_none_ne_some h
    cases Option.some.inj h
    refine ⟨fun regs => BitVec.ofInt 64 ((regs.getRegOrSp b).signed + Int64.toInt _),
      fun _ _ => rfl, fun r1 r2 hreg => by dsimp only; rw [getRegOrSp_congr b hreg]⟩
  | reg mr =>
    rcases mr with ⟨⟨wx, rx⟩, ext⟩
    cases Option.some.inj h
    refine ⟨fun regs =>
      BitVec.ofInt 64 ((regs.getRegOrSp b).signed +
        BitVec.apply_mem_extend (regs.getRegOrZr64 rx.base) ext),
      fun _ _ => rfl, fun r1 r2 hreg => by
        dsimp only
        rw [getRegOrSp_congr b (fun r hr => hreg r (List.mem_append_left _ hr))]
        rcases rx with ⟨bx, _⟩
        cases bx with
        | XZR => rfl
        | reg xr =>
          have hb := hreg (.reg xr) (List.mem_append_right _ List.mem_cons_self)
          dsimp only [Reg64s.getRegOrSp64] at hb
          dsimp only [Reg64s.getRegOrZr64, RegOrZr.base]; rw [hb]⟩

private theorem checkSP_any_eq (a : AddrExpr) (s : MachineData) (k : Effects)
    (post : MachineState → Prop) :
    (a.checkSPAlignment s (fun _ => k)).All post ↔
      (a.base = .low .SP .W64 → (s.regs.SP.toBitVec % 16#64 != 0#64) = false) ∧ k.All post := by
  rcases a with ⟨b, off⟩
  dsimp only [AddrExpr.checkSPAlignment]
  cases b with | low bsp =>
  cases bsp with
  | SP =>
    simp only [Reg64s.getRegOrSp_sp64]
    by_cases hal : (s.regs.SP.toBitVec % 16#64 != 0#64) = true
    · simp [hal, Kraken.Effects.All]
    · simp [Bool.eq_false_iff.mpr hal]
  | reg _ => simp

public theorem otherLoadRW_step {d : Directive} {rds : List XRegOrSp} {wr? : Option XReg}
    (h : otherLoadRW? d = some (rds, wr?)) : Nonempty (OtherLoadSpec d rds wr?) := by
  have mkSpec : ∀ {w : RegWidth} (a : AddrExpr) (mw : MemWidth) (dst : RegOrZr w)
      (conv : mw.type → w.type) (hpa : pureAddrReads? a = some rds) (hwr : regOrZrXReg? dst = wr?)
      (hI : ∀ [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
        (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
        (post : MachineState → Prop),
        (d.interp s p next jmp).All post ↔
          (a.interpLoad (w := mw) s p (fun val s' => s'.setRegOrZr dst (conv val) next)).All post),
      Nonempty (OtherLoadSpec d rds wr?) := by
    intro w a mw dst conv hpa hwr hI
    obtain ⟨addrFn, heval, hcongr⟩ := addrExpr_pure_eval hpa
    let val64 : mw.type → BitVec 64 := fun v =>
      match w, conv v with | .W64, x => x | .W32, x => x.zeroExtend 64
    refine ⟨⟨fun regs => a.base = .low .SP .W64 → (regs.SP.toBitVec % 16#64 != 0#64) = false,
      addrFn, mw, val64, ?_, fun r1 r2 hsp => by rw [hsp], hcongr⟩⟩
    intro _ s p next jmp post
    rw [hI s p next jmp post]
    simp only [AddrExpr.interpLoad, heval, checkSP_any_eq, loadAll_iff, MachineData.setRegOrZr]
    subst hwr; rcases dst with ⟨bx, _⟩; cases bx <;> cases w <;> rfl
  cases d with
  | label _ | byteArray _ | word _ _ => exact opt_none_ne_some h
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | LDRB dst a =>
      rcases Option.map_eq_some_iff.mp h with ⟨_, hpa, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact mkSpec a .W8 dst (·.zeroExtend RegWidth.W32.bits) hpa rfl (fun _ _ _ _ _ => Iff.rfl)
    | @LDRSB w dst a =>
      rcases Option.map_eq_some_iff.mp h with ⟨_, hpa, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact mkSpec a .W8 dst (·.signExtend w.bits) hpa rfl (fun _ _ _ _ _ => Iff.rfl)
    | LDRH dst a =>
      rcases Option.map_eq_some_iff.mp h with ⟨_, hpa, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact mkSpec a .W16 dst (·.zeroExtend RegWidth.W32.bits) hpa rfl (fun _ _ _ _ _ => Iff.rfl)
    | @LDRSH w dst a =>
      rcases Option.map_eq_some_iff.mp h with ⟨_, hpa, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact mkSpec a .W16 dst (·.signExtend w.bits) hpa rfl (fun _ _ _ _ _ => Iff.rfl)
    | LDRSW dst src =>
      cases src with
      | lit _ => exact opt_none_ne_some h
      | addr a =>
        rcases Option.map_eq_some_iff.mp h with ⟨_, hpa, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact mkSpec a .W32 dst (·.signExtend RegWidth.W64.bits) hpa rfl
          (fun _ _ _ _ _ => Iff.rfl)
    | @LDR w dst src =>
      cases src with
      | lit _ => exact opt_none_ne_some h
      | addr a =>
        rcases a with ⟨b, off⟩
        cases off with
        | imm _ => exact opt_none_ne_some h
        | reg mr =>
          rcases mr with ⟨⟨wx, rx⟩, ext⟩
          rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
          exact mkSpec { base := b, off := .reg { reg := ⟨wx, rx⟩, ext := ext } }
            (w : MemWidth) dst id rfl rfl (fun _ _ _ _ _ => Iff.rfl)
    | _ => exact opt_none_ne_some h

public theorem offDisjointBytes_pair_disj {o1 o2 : Int64} {w1 w2 : RegWidth}
    (h : offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat) = true)
    (bval : BitVec 64) :
    (∀ i < (w1 : MemWidth).bytes, ∀ j < (w2 : MemWidth).bytes,
      BitVec.ofInt 64 (bval.signed + o1.toInt) + BitVec.ofNat 64 i ≠
        BitVec.ofInt 64 (bval.signed + o2.toInt) + BitVec.ofNat 64 j) ∧
    (∀ i < (w1 : MemWidth).bytes, ∀ j < (w2 : MemWidth).bytes,
      BitVec.ofInt 64 (bval.signed + o1.toInt) + BitVec.ofNat 64 i ≠
        (BitVec.ofInt 64 (bval.signed + o2.toInt) + w2.bytesv) + BitVec.ofNat 64 j) := by
  have hs1 : (regWidthScale w1).toNat = (w1 : MemWidth).bytes := by cases w1 <;> rfl
  have hs2 : (regWidthScale w2).toNat = (w2 : MemWidth).bytes := by cases w2 <;> rfl
  have hb1 : (w1 : MemWidth).bytes < 2 ^ 64 := by cases w1 <;> decide
  have hb2 : 2 * (w2 : MemWidth).bytes < 2 ^ 64 := by cases w2 <;> decide
  rw [hs1, hs2] at h
  refine ⟨fun i hi j hj => offDisjointBytes_addr_ne h hb1 hb2 bval hi (by omega),
    fun i hi j hj => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offDisjointBytes_addr_ne h hb1 hb2 bval hi (by omega)

end LeanQbe.T.Arm64
