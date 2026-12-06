/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPair
public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.Arm64.Targ
public import LeanQbe.T.RegaLemmas4
import Kraken.AArch64.Regs
import Kraken.SeparationMem
import Kraken.Mem
import LeanQbe.T.OpsLemmas

/-!
# Soundness of AArch64 `STR`/`LDR` → `STP`/`LDP` Pairing (`IselPairLemmas`)

Proves:
1. Local omnisemantics bi-simulation (`pairStep_effects_iff`, `pairStep_wp_iff`): replacing any
   adjacent pair `[d1, d2]` matched by `pairStep? d1 d2 = some dp` with `[dp]` preserves
   `Effects.All post` and `Program.wp p Q E s` in both directions.
2. Whole-list trace simulation and `Rega.lowerFn` compatibility (`lowerFn_pair_correct`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open Std
open LeanQbe.T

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
  have hdiff : r1 ≠ r2 := by simpa [sameRegOrZr] using hne
  rcases r1 with ⟨x1, w1⟩
  rcases r2 with ⟨x2, w2⟩
  cases w <;> cases x1 <;> cases x2
  all_goals first
    | rfl
    | exact absurd rfl hdiff
    | (rename_i a b
       have hab : a ≠ b := fun e => hdiff (e ▸ rfl)
       exact Reg64s.setXReg_setXReg_comm regs a b _ _ hab)

private theorem getRegOrSp_setRegOrZr_of_noConflict {w : RegWidth} (regs : Reg64s)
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
      have hne' : a ≠ b := by simpa [regOrZrConflictsBase] using hnc
      cases w <;> simp [Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne']

private theorem sp_setRegOrZr {w : RegWidth} (regs : Reg64s) (dst : RegOrZr w) (v : w.type) :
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

private theorem addrEval_mkUnindexedImm [Labels] (b : RegOrSp .W64) (o : Int64)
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
  simp only [MachineData.load, Effects.All]
  cases hm : Mem.loadInt s.dmem addr w.bytes with
  | none => simp [Effects.All]
  | some i => simp

private theorem storeAll_iff {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {v : w.type} {next : MachineData → Effects} {post : MachineState → Prop} :
    (s.store addr v next).All post ↔
      (∃ i, Mem.loadInt s.dmem addr w.bytes = some i) ∧
        (next { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  simp only [MachineData.store, Effects.All]
  cases hm : Mem.loadInt s.dmem addr w.bytes with
  | none => simp [Effects.All]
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
  simp only [AddrExpr.checkSPAlignment, mkUnindexedImm]
  cases b with | low bsp =>
  cases bsp with
  | SP =>
    simp only [Reg64s.getRegOrSp_sp64]
    by_cases hal : (s.regs.SP.toBitVec % 16#64 != 0#64) = true
    · simp [hal, Effects.All]
    · have halF : (s.regs.SP.toBitVec % 16#64 != 0#64) = false := Bool.eq_false_iff.mpr hal
      simp [halF]
  | reg rx => simp

private theorem pairStoreAux_effects_iff {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp)
    [Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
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
  dsimp only [pairStoreAux?] at h
  by_cases hb : b1 = b2
  · subst hb
    simp only [↓reduceIte] at h
    cases ho : pairOffsets? w o1 o2 with
    | none => simp [ho] at h
    | some p3 =>
      rcases p3 with ⟨lo, inOrd⟩
      simp only [ho, Option.some.injEq] at h
      subst h
      have hspec := pairOffsets_spec ho
      simp only [_root_.Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
        addrEval_mkUnindexedImm, Effects.All]
      rw [checkSP_all_eq b1 o1, checkSP_all_eq b1 lo]
      cases inOrd
      · rcases hspec.2 rfl with ⟨hlo, hhi⟩
        rw [hlo]
        simp only [storeAll_iff, Effects.All, checkSP_all_eq]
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
        simp only [storeAll_iff, Effects.All, checkSP_all_eq]
        have had := addr_plus_width_bytes (s.regs.getRegOrSp b1) o1 o2 w hhi
        rw [had]
        constructor
        · rintro ⟨hsp, ⟨_, ha1⟩, _, ⟨_, ha2⟩, hq⟩
          exact ⟨hsp, ⟨_, ha1⟩, ⟨_, ha2⟩, hq⟩
        · rintro ⟨hsp, ⟨_, ha1⟩, ⟨_, ha2⟩, hq⟩
          exact ⟨hsp, ⟨_, ha1⟩, hsp, ⟨_, ha2⟩, hq⟩
  · simp [hb] at h

private theorem pairLoadAux_effects_iff {w : RegWidth} {r1 r2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairLoadAux? w r1 b1 o1 r2 b2 o2 = some dp)
    [Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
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
  dsimp only [pairLoadAux?] at h
  by_cases hcond : b1 = b2 ∧ sameRegOrZr r1 r2 = false ∧ regOrZrConflictsBase r1 b1 = false
  · rcases hcond with ⟨rfl, hne, hnc⟩
    simp only [hne, hnc, and_self, ↓reduceIte] at h
    cases ho : pairOffsets? w o1 o2 with
    | none => simp [ho] at h
    | some p3 =>
      rcases p3 with ⟨lo, inOrd⟩
      simp only [ho, Option.some.injEq] at h
      subst h
      have hspec := pairOffsets_spec ho
      have hbase_eq : ∀ v, (s.regs.setRegOrZr r1 v).getRegOrSp b1 = s.regs.getRegOrSp b1 :=
        fun v => getRegOrSp_setRegOrZr_of_noConflict s.regs r1 b1 v hnc
      have hsp_eq : ∀ v, (s.regs.setRegOrZr r1 v).SP = s.regs.SP :=
        fun v => sp_setRegOrZr s.regs r1 v
      have hcomm : ∀ v1 v2,
          (s.regs.setRegOrZr r1 v1).setRegOrZr r2 v2 =
          (s.regs.setRegOrZr r2 v2).setRegOrZr r1 v1 :=
        fun v1 v2 => setRegOrZr_comm s.regs r1 r2 v1 v2 hne
      simp only [_root_.Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
        AddrExpr.interpLoad, addrEval_mkUnindexedImm, MachineData.setRegOrZr, Effects.All]
      rw [checkSP_all_eq b1 o1, checkSP_all_eq b1 lo]
      cases inOrd
      · rcases hspec.2 rfl with ⟨hlo, hhi⟩
        rw [hlo]
        have had := addr_plus_width_bytes (s.regs.getRegOrSp b1) o2 o1 w hhi
        simp only [loadAll_iff, Effects.All, checkSP_all_eq, hsp_eq, hbase_eq, had]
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
        simp only [loadAll_iff, Effects.All, checkSP_all_eq, hsp_eq, hbase_eq, had]
        constructor
        · rintro ⟨hsp, i1, hi1, _, i2, hi2, hpost⟩
          exact ⟨hsp, i1, hi1, i2, hi2, hpost⟩
        · rintro ⟨hsp, i1, hi1, i2, hi2, hpost⟩
          exact ⟨hsp, i1, hi1, hsp, i2, hi2, hpost⟩
  · simp [hcond] at h

theorem pairStep_effects_iff {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp)
    [Labels] (p1 p2 p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ => d2.interp s₁ p2 next jmp2) jmp1).All post ↔
    (dp.interp s p next jmp).All post := by
  dsimp only [pairStep?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    have hd1 := pairCand_toDir hc1
    cases hc2 : pairCand? d2 with
    | none => simp [hc1, hc2] at h
    | some c2 =>
      have hd2 := pairCand_toDir hc2
      simp only [hc1, hc2] at h
      subst hd1; subst hd2
      cases c1 with
      | store w1 s1 b1 o1 =>
        cases c2 with
        | store w2 s2 b2 o2 =>
          cases w1 <;> cases w2
          · exact pairStoreAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post
          · simp at h
          · simp at h
          · exact pairStoreAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post
        | load _ _ _ _ => cases w1 <;> simp at h
      | load w1 r1 b1 o1 =>
        cases c2 with
        | store _ _ _ _ => cases w1 <;> simp at h
        | load w2 r2 b2 o2 =>
          cases w1 <;> cases w2
          · exact pairLoadAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post
          · simp at h
          · simp at h
          · exact pairLoadAux_effects_iff h p1 p2 p s next jmp1 jmp2 jmp post

/-! ## 1b. Three-Instruction `3 -> 2` Peephole Bisimulation (`pairStep3_effects_iff`) -/

private theorem setRegOrZr_comm_any {w1 w2 : RegWidth} (regs : Reg64s)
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
       have hab : a ≠ b := by simpa [regOrZrConflictsReg] using hnc
       exact Reg64s.setXReg_setXReg_comm regs a b _ _ hab)

private theorem setXReg_setRegOrZr_comm {w : RegWidth} (regs : Reg64s)
    (r : RegOrZr w) (d : XReg) (v1 : w.type) (v2 : BitVec 64)
    (hnc : regOrZrConflictsBase r (.low (.reg d) .W64) = false) :
    (regs.setRegOrZr r v1).setXReg d v2 = (regs.setXReg d v2).setRegOrZr r v1 := by
  rcases r with ⟨x, _⟩
  cases x with
  | XZR => cases w <;> rfl
  | reg a =>
    have hne : a ≠ d := by simpa [regOrZrConflictsBase] using hnc
    cases w <;> exact Reg64s.setXReg_setXReg_comm regs a d _ _ hne

private theorem getRegOrZr_setXReg_of_noConflict {w : RegWidth} (regs : Reg64s)
    (r : RegOrZr w) (d : XReg) (v : BitVec 64)
    (hnc : regOrZrConflictsBase r (.low (.reg d) .W64) = false) :
    (regs.setXReg d v).getRegOrZr r = regs.getRegOrZr r := by
  rcases r with ⟨x, _⟩
  cases x with
  | XZR => cases w <;> rfl
  | reg a =>
    have hne : d ≠ a := fun e => by subst e; simp [regOrZrConflictsBase] at hnc
    cases w <;> simp [Reg64s.getRegOrZr_reg32, Reg64s.getRegOrZr_reg64,
      Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne]

private theorem getRegOrSp_setXReg_of_ne (regs : Reg64s) (b : RegOrSp .W64)
    (d : XReg) (v : BitVec 64) (hne : b ≠ .low (.reg d) .W64) :
    (regs.setXReg d v).getRegOrSp b = regs.getRegOrSp b := by
  rcases b with ⟨y, _⟩
  cases y with
  | SP => simp [Reg64s.getRegOrSp_sp64, Reg64s.SP_setXReg]
  | reg a =>
    have hne' : d ≠ a := fun e => hne (e ▸ rfl)
    simp [Reg64s.getRegOrSp_reg64, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne']

private theorem getXReg_setRegOrZr_of_noConflict {w : RegWidth} (regs : Reg64s)
    (r : RegOrZr w) (a : XReg) (v : w.type)
    (hnc : regOrZrConflictsBase r (.low (.reg a) .W64) = false) :
    (regs.setRegOrZr r v).getXReg a = regs.getXReg a := by
  have h := getRegOrSp_setRegOrZr_of_noConflict regs r (.low (.reg a) .W64) v hnc
  simp only [Reg64s.getRegOrSp_reg64] at h
  exact UInt64.eq_of_toBitVec_eq h

private theorem offDisjoint_addr_ne {o1 o2 : Int64} {w1 w2 : RegWidth}
    (h : offDisjoint o1 w1 o2 w2 = true) (bval : BitVec 64)
    {i j : Nat} (hi : i < (w1 : MemWidth).bytes) (hj : j < (w2 : MemWidth).bytes) :
    BitVec.ofInt 64 (bval.signed + o1.toInt) + BitVec.ofNat 64 i ≠
      BitVec.ofInt 64 (bval.signed + o2.toInt) + BitVec.ofNat 64 j := by
  simp only [offDisjoint, decide_eq_true_eq] at h
  have hs1 : (regWidthScale w1).toNat = (w1 : MemWidth).bytes := by cases w1 <;> rfl
  have hs2 : (regWidthScale w2).toNat = (w2 : MemWidth).bytes := by cases w2 <;> rfl
  rw [hs1, hs2] at h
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
  have hb1 : (w1 : MemWidth).bytes < 2 ^ 64 := by cases w1 <;> decide
  have hb2 : (w2 : MemWidth).bytes < 2 ^ 64 := by cases w2 <;> decide
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

private theorem mem_loadInt_storeInt_disjoint (m : Mem 64) (a1 a2 : BitVec 64) {sc1 sc2 : Nat}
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

private theorem mem_storeInt_comm_disjoint (m : Mem 64) (a1 a2 : BitVec 64) {sc1 sc2 : Nat}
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
private def idxAddrVal (regs : Reg64s) (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) :
    BitVec 64 :=
  let rbv := (regs.getXReg rb).toBitVec
  let riv := (regs.getXReg ri).toBitVec
  let ext := if zext then (riv.take 32).unsigned else riv.unsigned
  let sh := match amt with
    | .E0 => ext | .E1 => ext <<< 1 | .E2 => ext <<< 2 | .E3 => ext <<< 3
  BitVec.ofInt 64 (rbv.signed + sh)

private theorem idxAddrVal_congr {r1 r2 : Reg64s} {rb ri : XReg} {zext : Bool}
    {amt : MemExtendAmount}
    (hb : r1.getXReg rb = r2.getXReg rb) (hi : r1.getXReg ri = r2.getXReg ri) :
    idxAddrVal r1 rb ri zext amt = idxAddrVal r2 rb ri zext amt := by
  simp only [idxAddrVal, hb, hi]

private theorem mkIndexedAddr_eval [Labels] (rb ri : XReg) (zext : Bool)
    (amt : MemExtendAmount) (s : MachineData) (p : Std.Rco Int64) :
    (mkIndexedAddr rb ri zext amt).eval s p = (idxAddrVal s.regs rb ri zext amt, s) := by
  cases zext <;> cases amt <;>
    simp [mkIndexedAddr, idxAddrVal, AddrExpr.eval, MemExtRegExpr.interp,
      BitVec.apply_mem_extend, Reg64s.getRegOrSp_reg64, Reg64s.getRegOrZr64, RegOrZr.base,
      MemWidth.bits]

private theorem mkAddIdxX16_all_iff [Labels] (rb ri : XReg) (zext : Bool)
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
      simp only [mkAddIdxX16, Bool.false_eq_true, ↓reduceIte, memExtToInt64, idxAddrVal]
      simp only [_root_.Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
        MachineData.setRegOrZr, Reg64s.setRegOrZr_reg64, Reg64s.getRegOrZr_reg64, Effects.All]
      first
      | rw [show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hsh0]
      | rw [show (Int64.toInt 1).toNat = 1 from rfl, hsh]
      | rw [show (Int64.toInt 2).toNat = 2 from rfl, hsh]
      | rw [show (Int64.toInt 3).toNat = 3 from rfl, hsh])
  | true =>
    cases amt <;> (
      simp only [mkAddIdxX16, ↓reduceIte, memExtToExt, idxAddrVal]
      simp only [_root_.Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp,
        ExtRegExpr.interp, BitVec.apply_extend, MachineData.setRegOrSp, Reg64s.setRegOrSp_reg64,
        Reg64s.getRegOrSp_reg64, Reg64s.getRegOrZr64, RegOrZr.base, RegWidth.bits, MemWidth.bits,
        Effects.All, hext])

private theorem movImmDst_all_iff {d2 : Directive} {d : XReg} (hm : movImmDst? d2 = some d) :
    ∃ v : BitVec 64, ∀ [Labels] (s : MachineData) (p : Std.Rco Int64)
      (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
      (post : MachineState → Prop),
      (d2.interp s p next jmp).All post ↔
        (next { s with regs := s.regs.setXReg d v }).All post := by
  dsimp only [movImmDst?] at hm
  split at hm
  · rename_i r imm sh
    simp only [Option.some.injEq] at hm; subst hm
    refine ⟨((BitVec.ofInt 64 (Int64.toInt imm)) &&& 0xFFFF#64) <<< sh.toNat, ?_⟩
    intro _ s p next jmp post
    rfl
  · rename_i r imm sh
    simp only [Option.some.injEq] at hm; subst hm
    refine ⟨~~~(((BitVec.ofInt 64 (Int64.toInt imm)) &&& 0xFFFF#64) <<< sh.toNat), ?_⟩
    intro _ s p next jmp post
    rfl
  · rename_i r imm
    simp only [Option.some.injEq] at hm; subst hm
    refine ⟨BitVec.ofInt 64 (Int64.toInt imm), ?_⟩
    intro _ s p next jmp post
    simp only [_root_.Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp,
      MachineData.setRegOrSp, Reg64s.setRegOrSp_reg64, Reg64s.getRegOrZr_xzr,
      RegWidth.bits, MemWidth.bits, Effects.All]
    have hz : (0 : BitVec 64) ||| BitVec.ofInt 64 (Int64.toInt imm) =
        BitVec.ofInt 64 (Int64.toInt imm) := BitVec.zero_or
    rw [hz]
  · cases hm

private theorem checkSP_mkIndexedAddr (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount)
    (s : MachineData) (k : Unit → Effects) :
    (mkIndexedAddr rb ri zext amt).checkSPAlignment s k = k () := rfl

private theorem str_unindexed_all_iff [Labels] {w : RegWidth} (src : RegOrZr w)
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
  simp only [_root_.Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    addrEval_mkUnindexedImm, checkSP_all_eq, storeAll_iff, Effects.All]

private theorem ldr_unindexed_all_iff [Labels] {w : RegWidth} (dst : RegOrZr w)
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
  simp only [_root_.Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, addrEval_mkUnindexedImm, MachineData.setRegOrZr, checkSP_all_eq,
    loadAll_iff, Effects.All]

private theorem str_indexed_all_iff [Labels] {w : RegWidth} (src : RegOrZr w)
    (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.STR src (mkIndexedAddr rb ri zext amt))))
      s p next jmp).All post ↔
    (∃ i, Mem.loadInt s.dmem (idxAddrVal s.regs rb ri zext amt) (w : MemWidth).bytes = some i) ∧
    (next { s with dmem := (Mem.storeInt s.dmem (idxAddrVal s.regs rb ri zext amt)
      (w : MemWidth).bytes (s.regs.getRegOrZr src).toInt) }).All post := by
  simp only [_root_.Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    checkSP_mkIndexedAddr, mkIndexedAddr_eval, storeAll_iff, Effects.All]

private theorem ldr_indexed_all_iff [Labels] {w : RegWidth} (dst : RegOrZr w)
    (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp
      (Kraken.Directive.instr (Instr.mk w (.LDR dst (.addr (mkIndexedAddr rb ri zext amt)))))
      s p next jmp).All post ↔
    ∃ i, Mem.loadInt s.dmem (idxAddrVal s.regs rb ri zext amt) (w : MemWidth).bytes = some i ∧
      (next { s with regs := s.regs.setRegOrZr dst (.ofInt (w : MemWidth).bits i) }).All post := by
  simp only [_root_.Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, checkSP_mkIndexedAddr, mkIndexedAddr_eval, MachineData.setRegOrZr,
    loadAll_iff, Effects.All]

private theorem pairStep3Idx_store_effects_iff {w : RegWidth} {t1 t2 : RegOrZr w}
    {rb ri : XReg} {zext : Bool} {amt : MemExtendAmount} {o3 : Int64} {dp2 : Directive}
    (hnc1 : regOrZrConflictsBase t1 (.low (.reg .X16) .W64) = false)
    (hp : pairStoreAux? w t1 (.low (.reg .X16) .W64) 0 t2 (.low (.reg .X16) .W64) o3 = some dp2)
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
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
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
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
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (_root_.Directive.interp (if isStore then Kraken.Directive.instr (Instr.mk w (.STR t1 a1))
      else Kraken.Directive.instr (Instr.mk w (.LDR t1 (.addr a1)))) s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  dsimp only [pairStep3IdxAux?] at h
  cases hi : indexedAddr? a1 with
  | none => simp [hi] at h
  | some idx =>
    rcases idx with ⟨rb, ri, zext, amt⟩
    have ha1 := mkIndexedAddr_of_indexedAddr hi
    subst ha1
    cases hc3 : pairCand? d3 with
    | none => simp [hi, hc3] at h
    | some c3 =>
      have hd3 := pairCand_toDir hc3
      simp only [hi, hc3] at h
      split at h
      · rename_i hcond
        rcases hcond with ⟨hd2, _, _, hnc16⟩
        subst hd2; subst hd3
        cases isStore <;> cases w <;> cases c3
        all_goals try (rename_i w3 _ _ _; cases w3)
        all_goals try dsimp only at h
        all_goals try (cases h; done)
        all_goals
          split at h
          · rename_i hc
            rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            first
            | (subst hc
               exact pairStep3Idx_store_effects_iff hnc16 hq p1 p2 p3 q1 q2 s next
                 jmp1 jmp2 jmp3 j1 j2 post)
            | (rcases hc with ⟨rfl, hncb, hnci⟩
               exact pairStep3Idx_load_effects_iff hnc16 hncb hnci hq p1 p2 p3 q1 q2 s next
                 jmp1 jmp2 jmp3 j1 j2 post)
          · cases h
      · cases h

private theorem pairStep3Idx_effects_iff {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Idx? d1 d2 d3 = some (dp1, dp2))
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  dsimp only [pairStep3Idx?] at h
  split at h
  · exact pairStep3IdxAux_effects_iff h p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
  · exact pairStep3IdxAux_effects_iff h p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
  · exact pairStep3IdxAux_effects_iff h p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
  · exact pairStep3IdxAux_effects_iff h p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
  · cases h

private theorem pairStep3Mov_store_effects_iff {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {d : XReg} {d2 dp2 : Directive}
    (hm : movImmDst? d2 = some d)
    (hb : b1 ≠ .low (.reg d) .W64)
    (hs1 : regOrZrConflictsBase s1 (.low (.reg d) .W64) = false)
    (hp : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp2)
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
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
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  dsimp only [pairStep3Mov?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    cases hm : movImmDst? d2 with
    | none => simp [hc1, hm] at h
    | some d =>
      cases hc3 : pairCand? d3 with
      | none => simp [hc1, hm, hc3] at h
      | some c3 =>
        have hd1 := pairCand_toDir hc1
        have hd3 := pairCand_toDir hc3
        simp only [hc1, hm, hc3] at h
        subst hd1; subst hd3
        cases c1 <;> cases c3
        all_goals try (rename_i w1 _ _ _ w3 _ _ _; cases w1 <;> cases w3)
        all_goals try dsimp only at h
        all_goals try (cases h; done)
        all_goals
          split at h
          · rename_i hcond
            rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact pairStep3Mov_store_effects_iff hm hcond.1 hcond.2 hq p1 p2 p3 q1 q2 s next
              jmp1 jmp2 jmp3 j1 j2 post
          · cases h

private theorem pairStep3Mem_load_effects_iff {w1 w2 : RegWidth} {r1 r3 : RegOrZr w1}
    {r2 : RegOrZr w2} {b1 b2 b3 : RegOrSp .W64} {o1 o2 o3 : Int64} {dp2 : Directive}
    (hnc1 : regOrZrConflictsBase r1 b2 = false)
    (hnc2 : regOrZrConflictsBase r2 b1 = false)
    (hnc12 : regOrZrConflictsReg r1 r2 = false)
    (hp : pairLoadAux? w1 r1 b1 o1 r3 b3 o3 = some dp2)
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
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
      cases x1 <;> cases x2 <;> simp [regOrZrConflictsReg] at hnc12 ⊢
      exact Ne.symm hnc12)]
  · rintro ⟨hsp2, i2, hi2, hsp1, i1, hi1, hpost⟩
    refine ⟨hsp1, i1, hi1, hsp2, i2, hi2, ?_⟩
    rwa [setRegOrZr_comm_any s.regs r1 r2 _ _ hnc12]

private theorem pairStep3Mem_store_effects_iff {w1 w2 : RegWidth} {s1 s3 : RegOrZr w1}
    {s2 : RegOrZr w2} {b1 b3 : RegOrSp .W64} {o1 o2 o3 : Int64} {dp2 : Directive}
    (hdisj : offDisjoint o1 w1 o2 w2 = true)
    (hp : pairStoreAux? w1 s1 b1 o1 s3 b3 o3 = some dp2)
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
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
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  dsimp only [pairStep3Mem?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    cases hc2 : pairCand? d2 with
    | none => simp [hc1, hc2] at h
    | some c2 =>
      cases hc3 : pairCand? d3 with
      | none => simp [hc1, hc2, hc3] at h
      | some c3 =>
        have hd1 := pairCand_toDir hc1
        have hd2 := pairCand_toDir hc2
        have hd3 := pairCand_toDir hc3
        simp only [hc1, hc2, hc3] at h
        subst hd1; subst hd2; subst hd3
        cases c1 with
        | store w1 s1 b1 o1 =>
          cases c2 with
          | load _ _ _ _ => cases w1 <;> cases c3 <;> simp at h
          | store w2 s2 b2 o2 =>
            cases c3 with
            | load _ _ _ _ => cases w1 <;> simp at h
            | store w3 s3 b3 o3 =>
              cases w1 <;> cases w3
              all_goals try (simp at h; done)
              all_goals
                dsimp only at h
                split at h
                · rename_i hcond
                  rcases hcond with ⟨rfl, hdisj⟩
                  rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
                  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
                  exact pairStep3Mem_store_effects_iff hdisj hq p1 p2 p3 q1 q2 s next
                    jmp1 jmp2 jmp3 j1 j2 post
                · cases h
        | load w1 r1 b1 o1 =>
          cases c2 with
          | store _ _ _ _ => cases w1 <;> cases c3 <;> simp at h
          | load w2 r2 b2 o2 =>
            cases c3 with
            | store _ _ _ _ => cases w1 <;> simp at h
            | load w3 r3 b3 o3 =>
              cases w1 <;> cases w3
              all_goals try (simp at h; done)
              all_goals
                dsimp only at h
                split at h
                · rename_i hcond
                  rcases hcond with ⟨hnc1, hnc2, hnc12⟩
                  rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
                  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
                  exact pairStep3Mem_load_effects_iff hnc1 hnc2 hnc12 hq p1 p2 p3 q1 q2 s next
                    jmp1 jmp2 jmp3 j1 j2 post
                · cases h

theorem pairStep3_effects_iff {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2))
    [Labels] (p1 p2 p3 q1 q2 : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp1 jmp2 jmp3 j1 j2 : Int64 → MachineData → Effects)
    (post : MachineState → Prop) :
    (d1.interp s p1 (fun s₁ =>
      d2.interp s₁ p2 (fun s₂ =>
        d3.interp s₂ p3 next jmp3) jmp2) jmp1).All post ↔
    (dp1.interp s q1 (fun s₁ =>
      dp2.interp s₁ q2 next j2) j1).All post := by
  dsimp only [pairStep3?] at h
  cases h1 : pairStep3Idx? d1 d2 d3 with
  | some p =>
    simp only [h1, Option.some.injEq] at h; subst h
    exact pairStep3Idx_effects_iff h1 p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
  | none =>
    simp only [h1] at h
    cases h2 : pairStep3Mov? d1 d2 d3 with
    | some p =>
      simp only [h2, Option.some.injEq] at h; subst h
      exact pairStep3Mov_effects_iff h2 p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post
    | none =>
      simp only [h2] at h
      exact pairStep3Mem_effects_iff h p1 p2 p3 q1 q2 s next jmp1 jmp2 jmp3 j1 j2 post

/-! ## 2. PC-Independent Pure Instructions (`isPureDir` / `isPureDir_all_iff`) -/

def isPureCE : ConstExpr → Bool
  | .int64 _ => true
  | .add a b | .sub a b => isPureCE a && isPureCE b
  | .pg_hi21 a | .lo12 a => isPureCE a
  | .label _ | .before_current_instruction | .after_current_instruction => false

def isPureExtOrImm : ExtOrImmReg → Bool
  | .ext _ => true
  | .imm i => isPureCE i.imm

def isPureAddrExpr (a : AddrExpr) : Bool :=
  match a.off with
  | .reg _ => true
  | .imm i => isPureCE i.imm

def isPureUnscaledAddr (a : UnscaledAddrExpr) : Bool :=
  isPureCE a.imm

def isPureLit : Literal → Bool
  | .addr _ => false
  | .pool lp => isPureCE lp.expr

def isPureAddrOrLit : AddrOrLit → Bool
  | .addr a => isPureAddrExpr a
  | .lit l => isPureLit l

def isPureOp {w : RegWidth} : Operation w → Bool
  | .LDR _ src | .LDRSW _ src => isPureAddrOrLit src
  | .STR _ dst | .LDP _ _ dst | .STP _ _ dst | .LDRB _ dst | .STRB _ dst
  | .LDRSB _ dst | .LDRH _ dst | .STRH _ dst | .LDRSH _ dst | .LDPSW _ _ dst =>
    isPureAddrExpr dst
  | .LDUR _ dst | .STUR _ dst | .LDURB _ dst | .STURB _ dst | .LDURSB _ dst
  | .LDURH _ dst | .STURH _ dst | .LDURSH _ dst | .LDURSW _ dst =>
    isPureUnscaledAddr dst
  | .ADD_e _ _ src2 | .ADDS_e _ _ src2 | .SUB_e _ _ src2 | .SUBS_e _ _ src2 =>
    isPureExtOrImm src2
  | .AND_i _ _ imm | .ANDS_i _ _ imm | .ORR_i _ _ imm | .EOR_i _ _ imm
  | .MOVZ _ imm _ | .MOVK _ imm _ | .MOVN _ imm _ => isPureCE imm
  | .ADR _ _ | .ADRP _ _ | .B _ | .B_cond _ _ | .BL _ | .BLR _ | .BR _ | .RET _
  | .CBZ _ _ | .CBNZ _ _ | .TBZ _ _ _ | .TBNZ _ _ _ => false
  | _ => true

def isPureInstr (i : Instr) : Bool :=
  isPureOp i.operation

def isPureDir : Directive → Bool
  | .instr i => isPureInstr i
  | _ => false

theorem isPureCE_interp_labels (L1 L2 : Labels) {e : ConstExpr} (h : isPureCE e = true)
    (p1 p2 : Std.Rco Int64) :
    (letI := L1; e.interp p1) = (letI := L2; e.interp p2) := by
  induction e with
  | int64 _ => rfl
  | add a b iha ihb =>
    simp only [isPureCE, Bool.and_eq_true] at h
    simp only [ConstExpr.interp, iha h.1, ihb h.2]
  | sub a b iha ihb =>
    simp only [isPureCE, Bool.and_eq_true] at h
    simp only [ConstExpr.interp, iha h.1, ihb h.2]
  | pg_hi21 a iha =>
    simp only [isPureCE] at h
    simp only [ConstExpr.interp, iha h]
  | lo12 a iha =>
    simp only [isPureCE] at h
    simp only [ConstExpr.interp, iha h]
  | label _ => simp [isPureCE] at h
  | before_current_instruction => simp [isPureCE] at h
  | after_current_instruction => simp [isPureCE] at h

theorem isPureCE_interp [L : Labels] {e : ConstExpr} (h : isPureCE e = true)
    (p1 p2 : Std.Rco Int64) : e.interp p1 = e.interp p2 :=
  isPureCE_interp_labels L L h p1 p2

private theorem isPureExtOrImm_interp_labels (L1 L2 : Labels) {w : RegWidth} {e : ExtOrImmReg}
    (h : isPureExtOrImm e = true) (regs : Reg64s) (p1 p2 : Std.Rco Int64) :
    (letI := L1; e.interp (w := w) regs p1) = (letI := L2; e.interp (w := w) regs p2) := by
  cases e with
  | ext _ => rfl
  | imm i =>
    simp only [isPureExtOrImm] at h
    simp only [ExtOrImmReg.interp, isPureCE_interp_labels L1 L2 h p1 p2]

private theorem isPureAddrExpr_eval_labels (L1 L2 : Labels) {a : AddrExpr}
    (h : isPureAddrExpr a = true) (s : MachineData) (p1 p2 : Std.Rco Int64) :
    (letI := L1; a.eval s p1) = (letI := L2; a.eval s p2) := by
  rcases a with ⟨base, off⟩
  cases off with
  | reg _ => rfl
  | imm i =>
    simp only [isPureAddrExpr] at h
    simp only [AddrExpr.eval, isPureCE_interp_labels L1 L2 h p1 p2]

private theorem isPureUnscaledAddr_eval_labels (L1 L2 : Labels) {a : UnscaledAddrExpr}
    (h : isPureUnscaledAddr a = true) (s : MachineData) (p1 p2 : Std.Rco Int64) :
    (letI := L1; a.eval s p1) = (letI := L2; a.eval s p2) := by
  simp only [UnscaledAddrExpr.eval, isPureCE_interp_labels L1 L2 h p1 p2]

private theorem checkSP_congr (m : AddrExpr) (s : MachineData) {k1 k2 : Unit → Effects}
    {P1 P2 : MachineState → Prop} (hk : ∀ u, (k1 u).All P1 ↔ (k2 u).All P2) :
    (m.checkSPAlignment s k1).All P1 ↔ (m.checkSPAlignment s k2).All P2 := by
  rcases m with ⟨b, off⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [AddrExpr.checkSPAlignment]
    split
    · simp [Effects.All]
    · exact hk ()
  | reg _ => exact hk ()

private theorem unscaled_checkSP_congr (m : UnscaledAddrExpr) (s : MachineData)
    {k1 k2 : Unit → Effects} {P1 P2 : MachineState → Prop}
    (hk : ∀ u, (k1 u).All P1 ↔ (k2 u).All P2) :
    (m.checkSPAlignment s k1).All P1 ↔ (m.checkSPAlignment s k2).All P2 := by
  rcases m with ⟨b, imm⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [UnscaledAddrExpr.checkSPAlignment]
    split
    · simp [Effects.All]
    · exact hk ()
  | reg _ => exact hk ()

private theorem load_congr (s : MachineData) (addr : BitVec 64) (w : MemWidth)
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (s.load addr w r1).All P1 ↔ (s.load addr w r2).All P2 := by
  simp only [MachineData.load, Effects.All]
  cases Mem.loadInt s.dmem addr w.bytes <;> simp [Effects.All, hr]

private theorem store_congr (s : MachineData) (addr : BitVec 64) {w : MemWidth} (v : w.type)
    {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ s', (r1 s').All P1 ↔ (r2 s').All P2) :
    (s.store addr v r1).All P1 ↔ (s.store addr v r2).All P2 := by
  simp only [MachineData.store, Effects.All]
  cases Mem.loadInt s.dmem addr w.bytes <;> simp [Effects.All, hr]

private theorem addrExpr_interpLoad_congr_labels (L1 L2 : Labels) {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; m.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; m.interpLoad (w := w) s p2 r2).All P2 := by
  simp only [AddrExpr.interpLoad]
  refine checkSP_congr m s fun _ => ?_
  rw [isPureAddrExpr_eval_labels L1 L2 hm s p1 p2]
  exact load_congr _ _ w hr

private theorem addrExpr_interpStore_congr_labels (L1 L2 : Labels) {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ s', (r1 s').All P1 ↔ (r2 s').All P2) :
    (letI := L1; m.interpStore s p1 val r1).All P1 ↔
      (letI := L2; m.interpStore s p2 val r2).All P2 := by
  simp only [AddrExpr.interpStore]
  refine checkSP_congr m s fun _ => ?_
  rw [isPureAddrExpr_eval_labels L1 L2 hm s p1 p2]
  exact store_congr _ _ val hr

private theorem unscaled_interpLoad_congr_labels (L1 L2 : Labels) {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; m.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; m.interpLoad (w := w) s p2 r2).All P2 := by
  simp only [UnscaledAddrExpr.interpLoad]
  refine unscaled_checkSP_congr m s fun _ => ?_
  rw [isPureUnscaledAddr_eval_labels L1 L2 hm s p1 p2]
  exact load_congr _ _ w hr

private theorem unscaled_interpStore_congr_labels (L1 L2 : Labels) {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ s', (r1 s').All P1 ↔ (r2 s').All P2) :
    (letI := L1; m.interpStore s p1 val r1).All P1 ↔
      (letI := L2; m.interpStore s p2 val r2).All P2 := by
  simp only [UnscaledAddrExpr.interpStore]
  refine unscaled_checkSP_congr m s fun _ => ?_
  rw [isPureUnscaledAddr_eval_labels L1 L2 hm s p1 p2]
  exact store_congr _ _ val hr

private theorem literal_interpLoad_congr_labels (L1 L2 : Labels) {l : Literal}
    (hl : isPureLit l = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; l.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; l.interpLoad (w := w) s p2 r2).All P2 := by
  cases l with
  | addr _ => simp [isPureLit] at hl
  | pool lp =>
    simp only [isPureLit] at hl
    simp only [Literal.interpLoad, isPureCE_interp_labels L1 L2 hl p1 p2]
    exact hr _ s

private theorem addrOrLit_interpLoad_congr_labels (L1 L2 : Labels) {e : AddrOrLit}
    (he : isPureAddrOrLit e = true) (s : MachineData) (p1 p2 : Std.Rco Int64) {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (letI := L1; e.interpLoad (w := w) s p1 r1).All P1 ↔
      (letI := L2; e.interpLoad (w := w) s p2 r2).All P2 := by
  cases e with
  | addr a => exact addrExpr_interpLoad_congr_labels L1 L2 he s p1 p2 hr
  | lit l => exact literal_interpLoad_congr_labels L1 L2 he s p1 p2 hr

theorem isPureDir_all_iff_labels (L1 L2 : Labels) {d : Directive} (hd : isPureDir d = true)
    (s : MachineData) (p1 p2 : Std.Rco Int64)
    (next1 next2 : MachineData → Effects)
    (jmp1 jmp2 : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (letI := L1; d.interp s p1 next1 jmp1).All P1 ↔
      (letI := L2; d.interp s p2 next2 jmp2).All P2 := by
  cases d with
  | label _ | byteArray _ | word _ _ => simp [isPureDir] at hd
  | instr ins =>
    rcases ins with ⟨w, op⟩
    simp only [isPureDir, isPureInstr] at hd
    simp only [_root_.Directive.interp, Instr.interp, Effects.All]
    cases op with
    | LDR dst src =>
      exact addrOrLit_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | STR src dst =>
      exact addrExpr_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | LDUR dst src =>
      exact unscaled_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | STUR src dst =>
      exact unscaled_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | LDP dst1 dst2 src =>
      dsimp only [Operation.interp]
      refine checkSP_congr src s fun _ => ?_
      rw [isPureAddrExpr_eval_labels L1 L2 hd s p1 p2]
      exact load_congr _ _ _ fun _ _ => load_congr _ _ _ fun _ _ => hnext _
    | STP src1 src2 dst =>
      dsimp only [Operation.interp]
      refine checkSP_congr dst s fun _ => ?_
      rw [isPureAddrExpr_eval_labels L1 L2 hd s p1 p2]
      exact store_congr _ _ _ fun _ => store_congr _ _ _ hnext
    | LDRB dst src | LDRSB dst src | LDRH dst src | LDRSH dst src =>
      exact addrExpr_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | LDURB dst src | LDURSB dst src | LDURH dst src | LDURSH dst src | LDURSW dst src =>
      exact unscaled_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | STRB src dst | STRH src dst =>
      exact addrExpr_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | STURB src dst | STURH src dst =>
      exact unscaled_interpStore_congr_labels L1 L2 hd s p1 p2 _ hnext
    | LDRSW dst src =>
      exact addrOrLit_interpLoad_congr_labels L1 L2 hd s p1 p2 fun _ _ => hnext _
    | LDPSW dst1 dst2 src =>
      dsimp only [Operation.interp]
      refine checkSP_congr src s fun _ => ?_
      rw [isPureAddrExpr_eval_labels L1 L2 hd s p1 p2]
      exact load_congr _ _ _ fun _ _ => load_congr _ _ _ fun _ _ => hnext _
    | ADD_e dst src1 src2 | ADDS_e dst src1 src2 | SUB_e dst src1 src2 | SUBS_e dst src1 src2 =>
      dsimp only [Operation.interp]
      rw [isPureExtOrImm_interp_labels L1 L2 hd s.regs p1 p2]
      exact hnext _
    | AND_i dst src1 imm | ANDS_i dst src1 imm | ORR_i dst src1 imm | EOR_i dst src1 imm
    | MOVZ dst imm shift | MOVK dst imm shift | MOVN dst imm shift =>
      dsimp only [Operation.interp]
      rw [isPureCE_interp_labels L1 L2 hd p1 p2]
      exact hnext _
    | ADR _ _ | ADRP _ _ | B _ | B_cond _ _ | BL _ | BLR _ | BR _ | RET _
    | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
      simp [isPureOp] at hd
    | _ =>
      exact hnext _

theorem isPureDir_all_iff [L : Labels] {d : Directive} (hd : isPureDir d = true)
    (s : MachineData) (p1 p2 : Std.Rco Int64)
    (next1 next2 : MachineData → Effects)
    (jmp1 jmp2 : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (d.interp s p1 next1 jmp1).All P1 ↔ (d.interp s p2 next2 jmp2).All P2 :=
  isPureDir_all_iff_labels L L hd s p1 p2 next1 next2 jmp1 jmp2 P1 P2 hnext

theorem pairStep_isPureDir {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    isPureDir d1 = true ∧ isPureDir d2 = true := by
  dsimp only [pairStep?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    cases hc2 : pairCand? d2 with
    | none => simp [hc1, hc2] at h
    | some c2 =>
      rw [pairCand_toDir hc1, pairCand_toDir hc2]
      cases c1 <;> cases c2 <;> exact ⟨rfl, rfl⟩

private theorem pairStoreAux_isPureDir {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp) : isPureDir dp = true := by
  dsimp only [pairStoreAux?] at h
  split at h
  · cases ho : pairOffsets? w o1 o2 <;> simp only [ho, Option.some.injEq] at h
    · cases h
    · subst h; rfl
  · cases h

private theorem pairLoadAux_isPureDir {w : RegWidth} {r1 r2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairLoadAux? w r1 b1 o1 r2 b2 o2 = some dp) : isPureDir dp = true := by
  dsimp only [pairLoadAux?] at h
  split at h
  · cases ho : pairOffsets? w o1 o2 <;> simp only [ho, Option.some.injEq] at h
    · cases h
    · subst h; rfl
  · cases h

private theorem pairStep3IdxAux_isPureDir {isStore : Bool} {w : RegWidth} {t1 : RegOrZr w}
    {a1 : AddrExpr} {d2 d3 dp1 dp2 : Directive}
    (h : pairStep3IdxAux? isStore w t1 a1 d2 d3 = some (dp1, dp2)) :
    isPureAddrExpr a1 = true ∧ isPureDir d2 = true ∧ isPureDir d3 = true ∧
    isPureDir dp1 = true ∧ isPureDir dp2 = true := by
  have hpureCand : ∀ {d c}, pairCand? d = some c → isPureDir d = true := fun {d c} hc => by
    rw [pairCand_toDir hc]; cases c <;> rfl
  dsimp only [pairStep3IdxAux?] at h
  cases hi : indexedAddr? a1 with
  | none => simp [hi] at h
  | some idx =>
    rcases idx with ⟨rb, ri, zext, amt⟩
    have ha := mkIndexedAddr_of_indexedAddr hi; subst ha
    cases hc3 : pairCand? d3 with
    | none => simp [hi, hc3] at h
    | some c3 =>
      simp only [hi, hc3] at h
      split at h
      · rename_i hcond
        have hd2 := hcond.1; subst hd2
        have hp2 : isPureDir (mkAddIdxX16 rb ri zext amt) = true := by cases zext <;> rfl
        have hp3 := hpureCand hc3
        cases isStore <;> cases w <;> cases c3
        all_goals try (rename_i w3 _ _ _; cases w3)
        all_goals try dsimp only at h
        all_goals try (cases h; done)
        all_goals
          split at h
          · rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
            simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            refine ⟨by cases zext <;> rfl, hp2, hp3, hp2, ?_⟩
            first | exact pairStoreAux_isPureDir hq | exact pairLoadAux_isPureDir hq
          · cases h
      · cases h

theorem pairStep3_isPureDir {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    isPureDir d1 = true ∧ isPureDir d2 = true ∧ isPureDir d3 = true ∧
    isPureDir dp1 = true ∧ isPureDir dp2 = true := by
  have hpureCand : ∀ {d c}, pairCand? d = some c → isPureDir d = true := fun {d c} hc => by
    rw [pairCand_toDir hc]; cases c <;> rfl
  dsimp only [pairStep3?] at h
  cases h1 : pairStep3Idx? d1 d2 d3 with
  | some p =>
    simp only [h1, Option.some.injEq] at h; subst h
    dsimp only [pairStep3Idx?] at h1
    split at h1
    · obtain ⟨ha, h2, h3, hp1, hp2⟩ := pairStep3IdxAux_isPureDir h1
      exact ⟨ha, h2, h3, hp1, hp2⟩
    · obtain ⟨ha, h2, h3, hp1, hp2⟩ := pairStep3IdxAux_isPureDir h1
      exact ⟨ha, h2, h3, hp1, hp2⟩
    · obtain ⟨ha, h2, h3, hp1, hp2⟩ := pairStep3IdxAux_isPureDir h1
      exact ⟨ha, h2, h3, hp1, hp2⟩
    · obtain ⟨ha, h2, h3, hp1, hp2⟩ := pairStep3IdxAux_isPureDir h1
      exact ⟨ha, h2, h3, hp1, hp2⟩
    · cases h1
  | none =>
    simp only [h1] at h
    cases h2 : pairStep3Mov? d1 d2 d3 with
    | some p =>
      simp only [h2, Option.some.injEq] at h; subst h
      dsimp only [pairStep3Mov?] at h2
      cases hc1 : pairCand? d1 with
      | none => simp [hc1] at h2
      | some c1 =>
        cases hm : movImmDst? d2 with
        | none => simp [hc1, hm] at h2
        | some d =>
          cases hc3 : pairCand? d3 with
          | none => simp [hc1, hm, hc3] at h2
          | some c3 =>
            simp only [hc1, hm, hc3] at h2
            have hp2 : isPureDir d2 = true := by
              dsimp only [movImmDst?] at hm
              split at hm <;> first | rfl | cases hm
            cases c1 <;> cases c3
            all_goals try (rename_i w1 _ _ _ w3 _ _ _; cases w1 <;> cases w3)
            all_goals try dsimp only at h2
            all_goals try (cases h2; done)
            all_goals
              split at h2
              · rcases Option.map_eq_some_iff.mp h2 with ⟨q, hq, heq⟩
                simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
                exact ⟨hpureCand hc1, hp2, hpureCand hc3, hp2, pairStoreAux_isPureDir hq⟩
              · cases h2
    | none =>
      simp only [h2] at h
      dsimp only [pairStep3Mem?] at h
      cases hc1 : pairCand? d1 with
      | none => simp [hc1] at h
      | some c1 =>
        cases hc2 : pairCand? d2 with
        | none => simp [hc1, hc2] at h
        | some c2 =>
          cases hc3 : pairCand? d3 with
          | none => simp [hc1, hc2, hc3] at h
          | some c3 =>
            simp only [hc1, hc2, hc3] at h
            cases c1 <;> cases c2 <;> cases c3
            all_goals try (rename_i w1 _ _ _ _ _ _ _ w3 _ _ _; cases w1 <;> cases w3)
            all_goals try dsimp only at h
            all_goals try (cases h; done)
            all_goals
              split at h
              · rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
                simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
                refine ⟨hpureCand hc1, hpureCand hc2, hpureCand hc3, hpureCand hc2, ?_⟩
                first | exact pairStoreAux_isPureDir hq | exact pairLoadAux_isPureDir hq
              · cases h

/-! ## 3. Paired-Program Machine (`pairMach`), Bisimulation, and `FallsTo` Lifting -/

/-- Synthetic 1-byte-per-instruction layout for local straight-line evaluation. -/
@[instance_reducible] def unitLayout : Kraken.Layout Instr ConstExpr where
  start := 0
  instrSize _ := 1
  instrSize_pos _ := by decide

private theorem unitLayout_sizeBefore_aux (n : Nat) (l : List Directive)
    (hl : ∀ d ∈ l, isPureDir d = true) (k : Nat) (hk : k ≤ l.length) :
    ((l.mapIdx fun idx d =>
      ({ directive := d, size := @Kraken.Layout.size Instr ConstExpr unitLayout d (n + idx) } :
        Kraken.Sized Directive)).take k |>.map (·.size)).sum = k := by
  induction l generalizing n k with
  | nil => simp [Nat.le_zero.mp hk]
  | cons d rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hd := hl d List.mem_cons_self
      cases d with
      | label _ | byteArray _ | word _ _ => simp [isPureDir] at hd
      | instr ins =>
        have hk' : k' ≤ rest.length := Nat.le_of_succ_le_succ hk
        have hih := ih (n + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) k' hk'
        simp only [List.mapIdx_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
          Kraken.Layout.size]
        have hshift :
            (rest.mapIdx fun idx d =>
              ({ directive := d,
                 size := @Kraken.Layout.size Instr ConstExpr unitLayout d (n + 1 + idx) } :
                Kraken.Sized Directive)) =
            (rest.mapIdx fun idx d =>
              ({ directive := d,
                 size := @Kraken.Layout.size Instr ConstExpr unitLayout d (n + (idx + 1)) } :
                Kraken.Sized Directive)) := by
          congr 1; funext idx d; simp [show n + 1 + idx = n + (idx + 1) from by omega]
        change unitLayout.instrSize (n + 0) +
          ((rest.mapIdx fun idx d =>
            ({ directive := d,
               size := @Kraken.Layout.size Instr ConstExpr unitLayout d (n + (idx + 1)) } :
              Kraken.Sized Directive)).take k' |>.map (·.size)).sum = k' + 1
        rw [← hshift, hih]
        have hsz : unitLayout.instrSize (n + 0) = 1 := rfl
        omega

private theorem unitLayout_sizeBefore_le (c : List Directive) (hc : ∀ d ∈ c, isPureDir d = true)
    (k : Nat) (hk : k ≤ c.length) : (unitLayout.apply c).sizeBefore k = k := by
  have h := unitLayout_sizeBefore_aux 0 c hc k hk
  simpa [Kraken.Executable.sizeBefore, Kraken.Layout.apply] using h

/-- Construct a Kraken `Host` for a pure straight-line directive list `c` of bounded length. -/
@[instance_reducible] def unitHost (c : List Directive) (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) : Host :=
  Host.ofLayout c unitLayout (by
    simpa [unitLayout_sizeBefore_le c hc c.length (Nat.le_refl _)] using hlen)

theorem unitHost_size {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {i : Nat} {d : Directive} (hi : c[i]? = some d) :
    (unitHost c hc hlen).layout.size d i = 1 := by
  have hd := hc d (List.mem_of_getElem? hi)
  cases d with
  | label _ | byteArray _ | word _ _ => simp [isPureDir] at hd
  | instr _ => rfl

theorem unitHost_addrOf_inj {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {i j : Nat} (hi : i ≤ c.length) (hj : j ≤ c.length)
    (heq : @Host.addrOf (unitHost c hc hlen) i = @Host.addrOf (unitHost c hc hlen) j) :
    i = j := by
  letI := unitHost c hc hlen
  have hsb := Host.sizeBefore_eq_of_addrOf_eq heq
  change (unitLayout.apply c).sizeBefore i = (unitLayout.apply c).sizeBefore j at hsb
  rw [unitLayout_sizeBefore_le c hc i hi, unitLayout_sizeBefore_le c hc j hj] at hsb
  omega

private theorem dropWhile_eq_nil_of {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) : l.dropWhile p = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem unitHost_step1_end {c : List Directive} (hc : ∀ d ∈ c, isPureDir d = true)
    (hlen : c.length < 2 ^ 64) {s : MachineData} {P : MachineState → Prop} :
    (letI := unitHost c hc hlen; step1 Host.exe ⟨s, Host.addrOf c.length⟩ P) ↔
      P ⟨s, @Host.addrOf (unitHost c hc hlen) c.length⟩ := by
  letI : Host := unitHost c hc hlen
  have hdw : Host.exe.withAddresses.dropWhile (·.addr ≠ Host.addrOf c.length) = [] := by
    refine dropWhile_eq_nil_of _ _ fun x hx => ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hk
    have hprog : Host.prog[k]? = c[k]? := rfl
    rw [hprog] at hk
    cases hck : c[k]? with
    | none => simp [hck] at hk
    | some dk =>
      simp only [hck, Option.map_some, Option.some.injEq] at hk
      subst hk
      have hlt : k < c.length := (List.getElem?_eq_some_iff.mp hck).1
      rw [decide_eq_true_iff]
      exact fun heq => Nat.ne_of_lt hlt
        (unitHost_addrOf_inj hc hlen (Nat.le_of_lt hlt) (Nat.le_refl _) heq)
  have hd : Host.exe.directivesAtAddress (Host.addrOf c.length) = [] := by
    rw [Kraken.Executable.directivesAtAddress, hdw]; rfl
  change step1 Host.exe ⟨s, Host.addrOf c.length⟩ P ↔ _
  simp [step1, _root_.Executable.step, hd, Directives.interp, Effects.All]

theorem host_addrOf_instr_inj (h : Host) {i j : Nat} {d1 d2 : Instr}
    (hi : h.prog[i]? = some (.instr d1)) (hj : h.prog[j]? = some (.instr d2))
    (heq : @Host.addrOf h i = @Host.addrOf h j) : i = j := by
  letI := h
  have hsb : Host.exe.sizeBefore i = Host.exe.sizeBefore j :=
    Host.sizeBefore_eq_of_addrOf_eq heq
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have hs1 : Host.exe.sizeBefore (i + 1) =
        Host.exe.sizeBefore i + Host.layout.instrSize i := by
      have hc : Host.exe.program[i]? = some ⟨.instr d1, Host.layout.instrSize i⟩ := by
        rw [Host.exe_getElem?, hi]; rfl
      exact Kraken.Executable.sizeBefore_succ Host.exe hc
    have hpos : 0 < Host.layout.instrSize i := Host.layout.instrSize_pos i
    have hmono : Host.exe.sizeBefore (i + 1) ≤ Host.exe.sizeBefore j :=
      Host.exe.sizeBefore_mono (Nat.succ_le_of_lt hlt)
    omega
  · rfl
  · have hs2 : Host.exe.sizeBefore (j + 1) =
        Host.exe.sizeBefore j + Host.layout.instrSize j := by
      have hc : Host.exe.program[j]? = some ⟨.instr d2, Host.layout.instrSize j⟩ := by
        rw [Host.exe_getElem?, hj]; rfl
      exact Kraken.Executable.sizeBefore_succ Host.exe hc
    have hpos : 0 < Host.layout.instrSize j := Host.layout.instrSize_pos j
    have hmono : Host.exe.sizeBefore (j + 1) ≤ Host.exe.sizeBefore i :=
      Host.exe.sizeBefore_mono (Nat.succ_le_of_lt hgt)
    omega

/-- Address type for the paired-code simulation machine: either a real address in the base
host executable or a virtual mid-point inside a `.paired` (`2 -> 1`) or `.paired3` (`3 -> 2`)
chunk. -/
inductive PairAddr
  | real (a : Int64)
  | mid (cIdx pIdx : Nat)
  | mid3_1 (cIdx pIdx : Nat)
  | mid3_2 (cIdx pIdx : Nat)
  deriving DecidableEq, Repr

/-- Machine state for `pairMach`. -/
structure PairState where
  data : MachineData
  pc : PairAddr

/-- A base Kraken host together with an embedded paired region `(pairDirs origCode)` at `k0`. -/
structure PairHost where
  base : armMach.Host
  origCode : List Directive
  k0 : Nat
  hk0 : k0 + (pairDirs origCode).length ≤ (armMach.prog base).length
  hInfix : (pairDirs origCode).IsInfixAt (armMach.prog base) k0

/-- Reconstruct the host directive list before pairing by replacing `(pairDirs origCode)` at `k0`
with `origCode`. -/
def origProg (hp : PairHost) : List Directive :=
  (armMach.prog hp.base).take hp.k0 ++ hp.origCode ++
    (armMach.prog hp.base).drop (hp.k0 + (pairDirs hp.origCode).length)

theorem origCode_infix_origProg (hp : PairHost) :
    hp.origCode.IsInfixAt (origProg hp) hp.k0 := by
  have hle := hp.hk0
  rw [List.IsInfixAt, origProg, List.append_assoc,
    List.drop_left' (List.length_take_of_le (by omega))]
  exact ⟨_, rfl⟩

/-- Starting offset in `cs.flatMap PairChunk.out` of chunk `cIdx`. -/
def chunkOutPos (cs : List PairChunk) (cIdx : Nat) : Nat :=
  ((cs.take cIdx).flatMap PairChunk.out).length

theorem chunkOutPos_getElem_single {cs : List PairChunk} {cIdx : Nat} {d : Directive}
    (hc : cs[cIdx]? = some (.single d)) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx]? = some d := by
  induction cs generalizing cIdx with
  | nil => simp at hc
  | cons c rest ih =>
    cases cIdx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp [chunkOutPos, PairChunk.out]
    | succ c' =>
      simp only [List.getElem?_cons_succ] at hc
      have hsub := ih hc
      dsimp only [chunkOutPos] at hsub ⊢
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      rw [List.getElem?_append_right (by omega)]
      simpa [Nat.add_sub_cancel_left] using hsub

theorem chunkOutPos_getElem_paired {cs : List PairChunk} {cIdx : Nat} {d1 d2 dp : Directive}
    {hpair : pairStep? d1 d2 = some dp}
    (hc : cs[cIdx]? = some (.paired d1 d2 dp hpair)) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx]? = some dp := by
  induction cs generalizing cIdx with
  | nil => simp at hc
  | cons c rest ih =>
    cases cIdx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp [chunkOutPos, PairChunk.out]
    | succ c' =>
      simp only [List.getElem?_cons_succ] at hc
      have hsub := ih hc
      dsimp only [chunkOutPos] at hsub ⊢
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      rw [List.getElem?_append_right (by omega)]
      simpa [Nat.add_sub_cancel_left] using hsub

theorem chunkOutPos_getElem_paired3 {cs : List PairChunk} {cIdx : Nat}
    {d1 d2 d3 dp1 dp2 : Directive} {hpair3 : pairStep3? d1 d2 d3 = some (dp1, dp2)}
    (hc : cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 hpair3)) :
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx]? = some dp1 ∧
    (cs.flatMap PairChunk.out)[chunkOutPos cs cIdx + 1]? = some dp2 := by
  induction cs generalizing cIdx with
  | nil => simp at hc
  | cons c rest ih =>
    cases cIdx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp [chunkOutPos, PairChunk.out]
    | succ c' =>
      simp only [List.getElem?_cons_succ] at hc
      obtain ⟨h1, h2⟩ := ih hc
      dsimp only [chunkOutPos] at h1 h2 ⊢
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      refine ⟨?_, ?_⟩
      · rw [List.getElem?_append_right (by omega)]
        simpa [Nat.add_sub_cancel_left] using h1
      · rw [List.getElem?_append_right (by omega)]
        rw [show c.out.length + ((rest.take c').flatMap PairChunk.out).length + 1 - c.out.length =
            ((rest.take c').flatMap PairChunk.out).length + 1 from by omega]
        exact h2

/-- Position of an `orig` offset inside `cs`: either aligned with output index `pIdx`
(`.atBase pIdx`), or at a virtual mid-point inside chunk `cIdx` starting at `pIdx`. -/
inductive ChunkPos
  | atBase (pIdx : Nat)
  | inPair (cIdx pIdx : Nat)
  | inPair3_1 (cIdx pIdx : Nat)
  | inPair3_2 (cIdx pIdx : Nat)
  deriving DecidableEq, Repr

/-- Shift chunk and output indices of a `ChunkPos` by `(dc, dp)`. -/
def ChunkPos.shift (dc dp : Nat) : ChunkPos → ChunkPos
  | .atBase p => .atBase (p + dp)
  | .inPair c p => .inPair (c + dc) (p + dp)
  | .inPair3_1 c p => .inPair3_1 (c + dc) (p + dp)
  | .inPair3_2 c p => .inPair3_2 (c + dc) (p + dp)

/-- Output index associated with a `ChunkPos`. -/
def ChunkPos.basePos : ChunkPos → Nat
  | .atBase p => p
  | .inPair _ p => p
  | .inPair3_1 _ p => p
  | .inPair3_2 _ p => p

/-- Map an offset `off` inside `cs.flatMap PairChunk.orig` (or past its end) to a `ChunkPos`. -/
def mapChunksPos : List PairChunk → Nat → Nat → Nat → ChunkPos
  | [], _, pIdx, off => .atBase (pIdx + off)
  | .single _ :: _, _, pIdx, 0 => .atBase pIdx
  | .single _ :: rest, cIdx, pIdx, off + 1 => mapChunksPos rest (cIdx + 1) (pIdx + 1) off
  | .paired _ _ _ _ :: _, _, pIdx, 0 => .atBase pIdx
  | .paired _ _ _ _ :: _, cIdx, pIdx, 1 => .inPair cIdx pIdx
  | .paired _ _ _ _ :: rest, cIdx, pIdx, off + 2 => mapChunksPos rest (cIdx + 1) (pIdx + 1) off
  | .paired3 _ _ _ _ _ _ :: _, _, pIdx, 0 => .atBase pIdx
  | .paired3 _ _ _ _ _ _ :: _, cIdx, pIdx, 1 => .inPair3_1 cIdx pIdx
  | .paired3 _ _ _ _ _ _ :: _, cIdx, pIdx, 2 => .inPair3_2 cIdx pIdx
  | .paired3 _ _ _ _ _ _ :: rest, cIdx, pIdx, off + 3 =>
    mapChunksPos rest (cIdx + 1) (pIdx + 2) off

private theorem mapChunksPos_shift (cs : List PairChunk) (cIdx dc pIdx dp off : Nat) :
    mapChunksPos cs (cIdx + dc) (pIdx + dp) off =
      (mapChunksPos cs cIdx pIdx off).shift dc dp := by
  induction cs generalizing cIdx pIdx off with
  | nil => simp [mapChunksPos, ChunkPos.shift]; omega
  | cons c rest ih =>
    cases c with
    | single _ =>
      cases off with
      | zero => rfl
      | succ off' =>
        dsimp only [mapChunksPos]
        rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
        exact ih (cIdx + 1) (pIdx + 1) off'
    | paired _ _ _ _ =>
      cases off with
      | zero => rfl
      | succ off' =>
        cases off' with
        | zero => rfl
        | succ off'' =>
          dsimp only [mapChunksPos]
          rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
          exact ih (cIdx + 1) (pIdx + 1) off''
    | paired3 _ _ _ _ _ _ =>
      cases off with
      | zero => rfl
      | succ off' =>
        cases off' with
        | zero => rfl
        | succ off'' =>
          cases off'' with
          | zero => rfl
          | succ off''' =>
            dsimp only [mapChunksPos]
            rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 2]
            exact ih (cIdx + 1) (pIdx + 2) off'''

private theorem flatMap_orig_cons_single (d : Directive) (rest : List PairChunk) :
    ((PairChunk.single d :: rest).flatMap PairChunk.orig).length =
      (rest.flatMap PairChunk.orig).length + 1 := by simp [PairChunk.orig]

private theorem flatMap_orig_cons_paired (d1 d2 dp : Directive)
    (h : pairStep? d1 d2 = some dp) (rest : List PairChunk) :
    ((PairChunk.paired d1 d2 dp h :: rest).flatMap PairChunk.orig).length =
      (rest.flatMap PairChunk.orig).length + 2 := by simp [PairChunk.orig]

private theorem flatMap_orig_cons_paired3 (d1 d2 d3 dp1 dp2 : Directive)
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) (rest : List PairChunk) :
    ((PairChunk.paired3 d1 d2 d3 dp1 dp2 h :: rest).flatMap PairChunk.orig).length =
      (rest.flatMap PairChunk.orig).length + 3 := by simp [PairChunk.orig]

private theorem flatMap_out_cons_single (d : Directive) (rest : List PairChunk) :
    ((PairChunk.single d :: rest).flatMap PairChunk.out).length =
      (rest.flatMap PairChunk.out).length + 1 := by simp [PairChunk.out]

private theorem flatMap_out_cons_paired (d1 d2 dp : Directive)
    (h : pairStep? d1 d2 = some dp) (rest : List PairChunk) :
    ((PairChunk.paired d1 d2 dp h :: rest).flatMap PairChunk.out).length =
      (rest.flatMap PairChunk.out).length + 1 := by simp [PairChunk.out]

private theorem flatMap_out_cons_paired3 (d1 d2 d3 dp1 dp2 : Directive)
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) (rest : List PairChunk) :
    ((PairChunk.paired3 d1 d2 d3 dp1 dp2 h :: rest).flatMap PairChunk.out).length =
      (rest.flatMap PairChunk.out).length + 2 := by simp [PairChunk.out]

theorem mapChunksPos_past (cs : List PairChunk) (off : Nat) :
    mapChunksPos cs 0 0 ((cs.flatMap PairChunk.orig).length + off) =
      .atBase ((cs.flatMap PairChunk.out).length + off) := by
  induction cs generalizing off with
  | nil => simp [mapChunksPos]
  | cons c rest ih =>
    cases c with
    | single d =>
      rw [flatMap_orig_cons_single, flatMap_out_cons_single]
      rw [show (rest.flatMap PairChunk.orig).length + 1 + off =
          ((rest.flatMap PairChunk.orig).length + off) + 1 from by omega]
      dsimp only [mapChunksPos]
      rw [← Nat.zero_add 1, mapChunksPos_shift, ih]
      simp [ChunkPos.shift]; omega
    | paired d1 d2 dp h =>
      rw [flatMap_orig_cons_paired, flatMap_out_cons_paired]
      rw [show (rest.flatMap PairChunk.orig).length + 2 + off =
          ((rest.flatMap PairChunk.orig).length + off) + 2 from by omega]
      dsimp only [mapChunksPos]
      rw [← Nat.zero_add 1, mapChunksPos_shift, ih]
      simp [ChunkPos.shift]; omega
    | paired3 d1 d2 d3 dp1 dp2 h =>
      rw [flatMap_orig_cons_paired3, flatMap_out_cons_paired3]
      rw [show (rest.flatMap PairChunk.orig).length + 3 + off =
          ((rest.flatMap PairChunk.orig).length + off) + 3 from by omega]
      dsimp only [mapChunksPos]
      rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
        mapChunksPos_shift, ih]
      simp [ChunkPos.shift]; omega

private theorem mapChunksPos_zero (cs : List PairChunk) (cIdx pIdx : Nat) :
    mapChunksPos cs cIdx pIdx 0 = .atBase pIdx := by
  cases cs with
  | nil => simp [mapChunksPos]
  | cons x _ => cases x <;> rfl

theorem mapChunksPos_atBase_spec (cs : List PairChunk) (off pIdx : Nat)
    (hoff : off < (cs.flatMap PairChunk.orig).length)
    (hm : mapChunksPos cs 0 0 off = .atBase pIdx) :
    pIdx < (cs.flatMap PairChunk.out).length ∧
    ∃ cIdx, cIdx < cs.length ∧ pIdx = chunkOutPos cs cIdx ∧
      match cs[cIdx]? with
      | some (.single d) =>
        (cs.flatMap PairChunk.orig)[off]? = some d ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some d ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 1)
      | some (.paired d1 _ dp _) =>
        (cs.flatMap PairChunk.orig)[off]? = some d1 ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some dp ∧
        mapChunksPos cs 0 0 (off + 1) = .inPair cIdx pIdx
      | some (.paired3 d1 _ _ dp1 dp2 _) =>
        (cs.flatMap PairChunk.orig)[off]? = some d1 ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some dp1 ∧
        (cs.flatMap PairChunk.out)[pIdx + 1]? = some dp2 ∧
        mapChunksPos cs 0 0 (off + 1) = .inPair3_1 cIdx pIdx
      | none => False := by
  induction cs generalizing off pIdx with
  | nil => simp at hoff
  | cons c rest ih =>
    cases c with
    | single d =>
      cases off with
      | zero =>
        simp only [mapChunksPos, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by simp [PairChunk.out], 0, by simp, rfl, ?_⟩
        simp [PairChunk.orig, PairChunk.out, mapChunksPos, mapChunksPos_zero]
      | succ off' =>
        simp only [mapChunksPos] at hm
        rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
        cases hsub : mapChunksPos rest 0 0 off' with
        | inPair _ _ | inPair3_1 _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
        | atBase p' =>
          simp only [hsub, ChunkPos.shift, ChunkPos.atBase.injEq] at hm; subst hm
          rw [flatMap_orig_cons_single] at hoff
          obtain ⟨hplt, c', hclt, hp', hrest⟩ := ih off' p' (by omega) hsub
          refine ⟨by rw [flatMap_out_cons_single]; omega, c' + 1, by simp; omega, ?_, ?_⟩
          · simp [chunkOutPos, PairChunk.out, hp']
          · have hnext : mapChunksPos (PairChunk.single d :: rest) 0 0 (off' + 1 + 1) =
                (mapChunksPos rest 0 0 (off' + 1)).shift 1 1 := by
              simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift]
            have hflat : ((PairChunk.single d :: rest).flatMap PairChunk.orig)[off' + 1]? =
                (rest.flatMap PairChunk.orig)[off']? := by simp [PairChunk.orig]
            have hout : ∀ k, ((PairChunk.single d :: rest).flatMap PairChunk.out)[k + 1]? =
                (rest.flatMap PairChunk.out)[k]? := fun _ => by simp [PairChunk.out]
            cases hc : rest[c']? with
            | none => simp [hc] at hrest
            | some x =>
              rw [hc] at hrest
              simp only [List.getElem?_cons_succ, hc, hflat, hnext]
              cases x <;>
                simp only [hrest, hout, ChunkPos.shift, show p' + 1 + 1 = (p' + 1) + 1 from rfl,
                  and_self]
    | paired d1 d2 dp hp =>
      cases off with
      | zero =>
        simp only [mapChunksPos, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by simp [PairChunk.out], 0, by simp, rfl, ?_⟩
        simp [PairChunk.orig, PairChunk.out, mapChunksPos]
      | succ off' =>
        cases off' with
        | zero => simp [mapChunksPos] at hm
        | succ off'' =>
          simp only [mapChunksPos] at hm
          rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
          cases hsub : mapChunksPos rest 0 0 off'' with
          | inPair _ _ | inPair3_1 _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
          | atBase p' =>
            simp only [hsub, ChunkPos.shift, ChunkPos.atBase.injEq] at hm; subst hm
            rw [flatMap_orig_cons_paired] at hoff
            obtain ⟨hplt, c', hclt, hp', hrest⟩ := ih off'' p' (by omega) hsub
            refine ⟨by rw [flatMap_out_cons_paired]; omega, c' + 1, by simp; omega, ?_, ?_⟩
            · simp [chunkOutPos, PairChunk.out, hp']
            · have hnext : mapChunksPos (PairChunk.paired d1 d2 dp hp :: rest) 0 0 (off'' + 2 + 1) =
                  (mapChunksPos rest 0 0 (off'' + 1)).shift 1 1 := by
                simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift]
              have hflat :
                  ((PairChunk.paired d1 d2 dp hp :: rest).flatMap PairChunk.orig)[off'' + 2]? =
                  (rest.flatMap PairChunk.orig)[off'']? := by simp [PairChunk.orig]
              have hout : ∀ k,
                  ((PairChunk.paired d1 d2 dp hp :: rest).flatMap PairChunk.out)[k + 1]? =
                  (rest.flatMap PairChunk.out)[k]? := fun _ => by simp [PairChunk.out]
              cases hc : rest[c']? with
              | none => simp [hc] at hrest
              | some x =>
                rw [hc] at hrest
                simp only [List.getElem?_cons_succ, hc, hflat, hnext]
                cases x <;>
                  simp only [hrest, hout, ChunkPos.shift, show p' + 1 + 1 = (p' + 1) + 1 from rfl,
                    and_self]
    | paired3 d1 d2 d3 dp1 dp2 hp =>
      cases off with
      | zero =>
        simp only [mapChunksPos, ChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by simp [PairChunk.out], 0, by simp, rfl, ?_⟩
        simp [PairChunk.orig, PairChunk.out, mapChunksPos]
      | succ off' =>
        cases off' with
        | zero => simp [mapChunksPos] at hm
        | succ off'' =>
          cases off'' with
          | zero => simp [mapChunksPos] at hm
          | succ off''' =>
            simp only [mapChunksPos] at hm
            rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
              mapChunksPos_shift] at hm
            cases hsub : mapChunksPos rest 0 0 off''' with
            | inPair _ _ | inPair3_1 _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
            | atBase p' =>
              simp only [hsub, ChunkPos.shift, ChunkPos.atBase.injEq] at hm; subst hm
              rw [flatMap_orig_cons_paired3] at hoff
              obtain ⟨hplt, c', hclt, hp', hrest⟩ := ih off''' p' (by omega) hsub
              refine ⟨by rw [flatMap_out_cons_paired3]; omega, c' + 1, by simp; omega, ?_, ?_⟩
              · simp [chunkOutPos, PairChunk.out, hp']
              · have hnext :
                    mapChunksPos (PairChunk.paired3 d1 d2 d3 dp1 dp2 hp :: rest) 0 0
                      (off''' + 3 + 1) =
                    (mapChunksPos rest 0 0 (off''' + 1)).shift 1 2 := by
                  simp only [mapChunksPos]
                  rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
                    mapChunksPos_shift]
                have hflat :
                    ((PairChunk.paired3 d1 d2 d3 dp1 dp2 hp :: rest).flatMap
                      PairChunk.orig)[off''' + 3]? =
                    (rest.flatMap PairChunk.orig)[off''']? := by simp [PairChunk.orig]
                have hout : ∀ k,
                    ((PairChunk.paired3 d1 d2 d3 dp1 dp2 hp :: rest).flatMap
                      PairChunk.out)[k + 2]? =
                    (rest.flatMap PairChunk.out)[k]? := fun _ => by simp [PairChunk.out]
                cases hc : rest[c']? with
                | none => simp [hc] at hrest
                | some x =>
                  rw [hc] at hrest
                  simp only [List.getElem?_cons_succ, hc, hflat, hnext]
                  cases x with
                  | single _ | paired _ _ _ _ =>
                    simp only [hrest, hout, ChunkPos.shift,
                      show p' + 1 + 2 = p' + 2 + 1 from by omega, and_self]
                  | paired3 _ _ _ _ _ _ =>
                    simp only [hrest, hout, ChunkPos.shift,
                      show p' + 2 + 1 = (p' + 1) + 2 from by omega, and_self]

theorem mapChunksPos_inPair_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair cIdx pIdx) :
    off < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 dp h,
        cs[cIdx]? = some (.paired d1 d2 dp h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d2 ∧
        (cs.flatMap PairChunk.out)[pIdx]? = some dp ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 1) := by
  induction cs generalizing off cIdx pIdx with
  | nil => simp [mapChunksPos] at hm
  | cons c rest ih =>
    cases c with
    | single d =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        simp only [mapChunksPos] at hm
        rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
        cases hsub : mapChunksPos rest 0 0 off' with
        | atBase _ | inPair3_1 _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
        | inPair c' p' =>
          simp only [hsub, ChunkPos.shift, ChunkPos.inPair.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          obtain ⟨hoff', hclt, hplt, hp', d1, d2, dp, hp, hget, hflat, hout, hnext⟩ :=
            ih off' c' p' hsub
          rw [flatMap_orig_cons_single, flatMap_out_cons_single]
          refine ⟨by omega, by simp; omega, by omega,
            by simp [chunkOutPos, PairChunk.out, hp'],
            d1, d2, dp, hp, hget, ?_, ?_, ?_⟩
          · simpa [PairChunk.orig] using hflat
          · simpa [PairChunk.out] using hout
          · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hnext]; rfl
    | paired d1 d2 dp hp =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        cases off' with
        | zero =>
          simp only [mapChunksPos, ChunkPos.inPair.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨by simp [PairChunk.orig], by simp, by simp [PairChunk.out], rfl,
            d1, d2, dp, hp, rfl, rfl, rfl, ?_⟩
          simp only [mapChunksPos, mapChunksPos_zero]
        | succ off'' =>
          simp only [mapChunksPos] at hm
          rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
          cases hsub : mapChunksPos rest 0 0 off'' with
          | atBase _ | inPair3_1 _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
          | inPair c' p' =>
            simp only [hsub, ChunkPos.shift, ChunkPos.inPair.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            obtain ⟨hoff'', hclt, hplt, hpos', d1', d2', dp', hp', hget, hflat, hout, hnext⟩ :=
              ih off'' c' p' hsub
            rw [flatMap_orig_cons_paired, flatMap_out_cons_paired]
            refine ⟨by omega, by simp; omega, by omega,
              by simp [chunkOutPos, PairChunk.out, hpos'],
              d1', d2', dp', hp', hget, ?_, ?_, ?_⟩
            · simpa [PairChunk.orig] using hflat
            · simpa [PairChunk.out] using hout
            · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hnext]; rfl
    | paired3 d1 d2 d3 dp1 dp2 hp =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        cases off' with
        | zero => simp [mapChunksPos] at hm
        | succ off'' =>
          cases off'' with
          | zero => simp [mapChunksPos] at hm
          | succ off''' =>
            simp only [mapChunksPos] at hm
            rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
              mapChunksPos_shift] at hm
            cases hsub : mapChunksPos rest 0 0 off''' with
            | atBase _ | inPair3_1 _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
            | inPair c' p' =>
              simp only [hsub, ChunkPos.shift, ChunkPos.inPair.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              obtain ⟨hoff''', hclt, hplt, hpos', d1', d2', dp', hp', hget, hflat, hout, hnext⟩ :=
                ih off''' c' p' hsub
              rw [flatMap_orig_cons_paired3, flatMap_out_cons_paired3]
              refine ⟨by omega, by simp; omega, by omega,
                by simp [chunkOutPos, PairChunk.out, hpos'],
                d1', d2', dp', hp', hget, ?_, ?_, ?_⟩
              · simpa [PairChunk.orig] using hflat
              · simpa [PairChunk.out] using hout
              · simp only [mapChunksPos]
                rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
                  mapChunksPos_shift, hnext]
                simp [ChunkPos.shift]; try omega

theorem mapChunksPos_inPair3_1_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair3_1 cIdx pIdx) :
    off + 1 < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx + 1 < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 d3 dp1 dp2 h,
        cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d2 ∧
        (cs.flatMap PairChunk.orig)[off + 1]? = some d3 ∧
        mapChunksPos cs 0 0 (off + 1) = .inPair3_2 cIdx pIdx := by
  induction cs generalizing off cIdx pIdx with
  | nil => simp [mapChunksPos] at hm
  | cons c rest ih =>
    cases c with
    | single d =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        simp only [mapChunksPos] at hm
        rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
        cases hsub : mapChunksPos rest 0 0 off' with
        | atBase _ | inPair _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
        | inPair3_1 c' p' =>
          simp only [hsub, ChunkPos.shift, ChunkPos.inPair3_1.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          obtain ⟨hoff', hclt, hplt, hp', d1, d2, d3, dp1, dp2, hp, hget, hf1, hf2, hnext⟩ :=
            ih off' c' p' hsub
          rw [flatMap_orig_cons_single, flatMap_out_cons_single]
          refine ⟨by omega, by simp; omega, by omega,
            by simp [chunkOutPos, PairChunk.out, hp'],
            d1, d2, d3, dp1, dp2, hp, hget, ?_, ?_, ?_⟩
          · simpa [PairChunk.orig] using hf1
          · simpa [PairChunk.orig] using hf2
          · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hnext]; rfl
    | paired d1 d2 dp hp =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        cases off' with
        | zero => simp [mapChunksPos] at hm
        | succ off'' =>
          simp only [mapChunksPos] at hm
          rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
          cases hsub : mapChunksPos rest 0 0 off'' with
          | atBase _ | inPair _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
          | inPair3_1 c' p' =>
            simp only [hsub, ChunkPos.shift, ChunkPos.inPair3_1.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            obtain ⟨hoff'', hclt, hplt, hpos', d1', d2', d3', dp1', dp2', hp',
                hget, hf1, hf2, hnext⟩ := ih off'' c' p' hsub
            rw [flatMap_orig_cons_paired, flatMap_out_cons_paired]
            refine ⟨by omega, by simp; omega, by omega,
              by simp [chunkOutPos, PairChunk.out, hpos'],
              d1', d2', d3', dp1', dp2', hp', hget, ?_, ?_, ?_⟩
            · simpa [PairChunk.orig] using hf1
            · simpa [PairChunk.orig] using hf2
            · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hnext]; rfl
    | paired3 d1 d2 d3 dp1 dp2 hp =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        cases off' with
        | zero =>
          simp only [mapChunksPos, ChunkPos.inPair3_1.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨by simp [PairChunk.orig], by simp, by simp [PairChunk.out], rfl,
            d1, d2, d3, dp1, dp2, hp, rfl, rfl, rfl, rfl⟩
        | succ off'' =>
          cases off'' with
          | zero => simp [mapChunksPos] at hm
          | succ off''' =>
            simp only [mapChunksPos] at hm
            rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
              mapChunksPos_shift] at hm
            cases hsub : mapChunksPos rest 0 0 off''' with
            | atBase _ | inPair _ _ | inPair3_2 _ _ => simp [hsub, ChunkPos.shift] at hm
            | inPair3_1 c' p' =>
              simp only [hsub, ChunkPos.shift, ChunkPos.inPair3_1.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              obtain ⟨hoff''', hclt, hplt, hpos', d1', d2', d3', dp1', dp2', hp',
                  hget, hf1, hf2, hnext⟩ := ih off''' c' p' hsub
              rw [flatMap_orig_cons_paired3, flatMap_out_cons_paired3]
              refine ⟨by omega, by simp; omega, by omega,
                by simp [chunkOutPos, PairChunk.out, hpos'],
                d1', d2', d3', dp1', dp2', hp', hget, ?_, ?_, ?_⟩
              · simpa [PairChunk.orig] using hf1
              · simpa [PairChunk.orig] using hf2
              · simp only [mapChunksPos]
                rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
                  mapChunksPos_shift, hnext]; rfl

theorem mapChunksPos_inPair3_2_spec (cs : List PairChunk) (off cIdx pIdx : Nat)
    (hm : mapChunksPos cs 0 0 off = .inPair3_2 cIdx pIdx) :
    off < (cs.flatMap PairChunk.orig).length ∧ cIdx < cs.length ∧
    pIdx + 1 < (cs.flatMap PairChunk.out).length ∧ pIdx = chunkOutPos cs cIdx ∧
      ∃ d1 d2 d3 dp1 dp2 h,
        cs[cIdx]? = some (.paired3 d1 d2 d3 dp1 dp2 h) ∧
        (cs.flatMap PairChunk.orig)[off]? = some d3 ∧
        mapChunksPos cs 0 0 (off + 1) = .atBase (pIdx + 2) := by
  induction cs generalizing off cIdx pIdx with
  | nil => simp [mapChunksPos] at hm
  | cons c rest ih =>
    cases c with
    | single d =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        simp only [mapChunksPos] at hm
        rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
        cases hsub : mapChunksPos rest 0 0 off' with
        | atBase _ | inPair _ _ | inPair3_1 _ _ => simp [hsub, ChunkPos.shift] at hm
        | inPair3_2 c' p' =>
          simp only [hsub, ChunkPos.shift, ChunkPos.inPair3_2.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          obtain ⟨hoff', hclt, hplt, hp', d1, d2, d3, dp1, dp2, hp, hget, hf, hnext⟩ :=
            ih off' c' p' hsub
          rw [flatMap_orig_cons_single, flatMap_out_cons_single]
          refine ⟨by omega, by simp; omega, by omega,
            by simp [chunkOutPos, PairChunk.out, hp'],
            d1, d2, d3, dp1, dp2, hp, hget, ?_, ?_⟩
          · simpa [PairChunk.orig] using hf
          · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hnext]
            simp [ChunkPos.shift]; try omega
    | paired d1 d2 dp hp =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        cases off' with
        | zero => simp [mapChunksPos] at hm
        | succ off'' =>
          simp only [mapChunksPos] at hm
          rw [← Nat.zero_add 1, mapChunksPos_shift] at hm
          cases hsub : mapChunksPos rest 0 0 off'' with
          | atBase _ | inPair _ _ | inPair3_1 _ _ => simp [hsub, ChunkPos.shift] at hm
          | inPair3_2 c' p' =>
            simp only [hsub, ChunkPos.shift, ChunkPos.inPair3_2.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            obtain ⟨hoff'', hclt, hplt, hpos', d1', d2', d3', dp1', dp2', hp', hget, hf, hnext⟩ :=
              ih off'' c' p' hsub
            rw [flatMap_orig_cons_paired, flatMap_out_cons_paired]
            refine ⟨by omega, by simp; omega, by omega,
              by simp [chunkOutPos, PairChunk.out, hpos'],
              d1', d2', d3', dp1', dp2', hp', hget, ?_, ?_⟩
            · simpa [PairChunk.orig] using hf
            · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hnext]
              simp [ChunkPos.shift]; try omega
    | paired3 d1 d2 d3 dp1 dp2 hp =>
      cases off with
      | zero => simp [mapChunksPos] at hm
      | succ off' =>
        cases off' with
        | zero => simp [mapChunksPos] at hm
        | succ off'' =>
          cases off'' with
          | zero =>
            simp only [mapChunksPos, ChunkPos.inPair3_2.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            refine ⟨by simp [PairChunk.orig], by simp, by simp [PairChunk.out], rfl,
              d1, d2, d3, dp1, dp2, hp, rfl, rfl, ?_⟩
            simp only [mapChunksPos, mapChunksPos_zero]
          | succ off''' =>
            simp only [mapChunksPos] at hm
            rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
              mapChunksPos_shift] at hm
            cases hsub : mapChunksPos rest 0 0 off''' with
            | atBase _ | inPair _ _ | inPair3_1 _ _ => simp [hsub, ChunkPos.shift] at hm
            | inPair3_2 c' p' =>
              simp only [hsub, ChunkPos.shift, ChunkPos.inPair3_2.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              obtain ⟨hoff''', hclt, hplt, hpos', d1', d2', d3', dp1', dp2', hp',
                  hget, hf, hnext⟩ := ih off''' c' p' hsub
              rw [flatMap_orig_cons_paired3, flatMap_out_cons_paired3]
              refine ⟨by omega, by simp; omega, by omega,
                by simp [chunkOutPos, PairChunk.out, hpos'],
                d1', d2', d3', dp1', dp2', hp', hget, ?_, ?_⟩
              · simpa [PairChunk.orig] using hf
              · simp only [mapChunksPos]
                rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
                  mapChunksPos_shift, hnext]
                simp [ChunkPos.shift]; try omega

theorem mapChunksPos_label_preimage (cs : List PairChunk) {pIdx : Nat} {l : Sym}
    (hc : (cs.flatMap PairChunk.out)[pIdx]? = some (.label l)) :
    ∃ off < (cs.flatMap PairChunk.orig).length,
      mapChunksPos cs 0 0 off = .atBase pIdx ∧
      (cs.flatMap PairChunk.orig)[off]? = some (.label l) := by
  induction cs generalizing pIdx with
  | nil => simp at hc
  | cons c rest ih =>
    cases c with
    | single d =>
      cases pIdx with
      | zero =>
        simp only [List.flatMap_cons, PairChunk.out, List.singleton_append,
          List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact ⟨0, by simp [PairChunk.orig], by simp [mapChunksPos], by simp [PairChunk.orig]⟩
      | succ p' =>
        simp only [List.flatMap_cons, PairChunk.out, List.singleton_append,
          List.getElem?_cons_succ] at hc
        obtain ⟨off', hoff', hm', hget'⟩ := ih hc
        rw [flatMap_orig_cons_single]
        refine ⟨off' + 1, by omega, ?_, ?_⟩
        · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hm']; rfl
        · simpa [PairChunk.orig] using hget'
    | paired d1 d2 dp hp =>
      cases pIdx with
      | zero =>
        simp only [List.flatMap_cons, PairChunk.out, List.singleton_append,
          List.getElem?_cons_zero, Option.some.injEq] at hc
        exact absurd hc (pairStep_not_label hp l).2.2
      | succ p' =>
        simp only [List.flatMap_cons, PairChunk.out, List.singleton_append,
          List.getElem?_cons_succ] at hc
        obtain ⟨off', hoff', hm', hget'⟩ := ih hc
        rw [flatMap_orig_cons_paired]
        refine ⟨off' + 2, by omega, ?_, ?_⟩
        · simp only [mapChunksPos]; rw [← Nat.zero_add 1, mapChunksPos_shift, hm']; rfl
        · simpa [PairChunk.orig] using hget'
    | paired3 d1 d2 d3 dp1 dp2 hp =>
      cases pIdx with
      | zero =>
        simp only [List.flatMap_cons, PairChunk.out, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, Option.some.injEq] at hc
        exact absurd hc (pairStep3_not_label hp l).2.2.2.1
      | succ p' =>
        cases p' with
        | zero =>
          simp only [List.flatMap_cons, PairChunk.out, List.cons_append, List.nil_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
          exact absurd hc (pairStep3_not_label hp l).2.2.2.2
        | succ p'' =>
          simp only [List.flatMap_cons, PairChunk.out, List.cons_append, List.nil_append,
            List.getElem?_cons_succ] at hc
          obtain ⟨off', hoff', hm', hget'⟩ := ih hc
          rw [flatMap_orig_cons_paired3]
          refine ⟨off' + 3, by omega, ?_, ?_⟩
          · simp only [mapChunksPos]
            rw [show (1 : Nat) = 0 + 1 from rfl, show (2 : Nat) = 0 + 2 from rfl,
              mapChunksPos_shift, hm']; rfl
          · simpa [PairChunk.orig] using hget'

/-- Address of the `i`-th directive of `origProg hp` in `pairMach`. -/
def pairAddrOf (hp : PairHost) (i : Nat) : PairAddr :=
  letI := hp.base
  if i < hp.k0 then .real (Host.addrOf i)
  else
    match mapChunksPos (pairChunks hp.origCode) 0 0 (i - hp.k0) with
    | .atBase pIdx => .real (Host.addrOf (hp.k0 + pIdx))
    | .inPair cIdx pIdx => .mid cIdx pIdx
    | .inPair3_1 cIdx pIdx => .mid3_1 cIdx pIdx
    | .inPair3_2 cIdx pIdx => .mid3_2 cIdx pIdx

end LeanQbe.T.Arm64
