/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.ByteSem
public import Kraken.RISCV.OmniSemantics
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeDatapath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.PipeInv
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x WriteBack-to-Kraken `byteStep1` Simulation & `Eventually` Elimination
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.WbToKraken`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning (`<= std3`) refinement bridge
connecting Bao1x's live pipeline invariant (`PipeInv`), live WriteBack commit/stutter theorems
(`wb_commit_updates_arch_of_pipeGhostInv`, `wb_stutter_preserves_arch_of_pipeGhostInv`), and
end-to-end datapath equivalence (`DecodeDatapath.bao1x_datapath_eq_kraken_rv32im`) directly to
`Kraken.RISCV.byteStep1 .rv32im` and multi-step `Kraken.Eventually` elimination:

1. **Architectural State Correspondence (`regsAgree32`, `memAgrees32`, `Bao1xKrakenRel`):**
   Couples Bao1x's ghost architectural state `(g.archReg0, g.archMem0, absPc s.1)` to
   `ks : Kraken.RISCV.MachineState 32`.
2. **One-Step Datapath Simulation (`instExec_refines_kraken_byteStep1`):**
   Every `InstExecMatchesDatapath` step inside `[baseAddr, baseAddr + img.size)` simulates
   `Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q` across all RV32IM instructions without
   requiring word-granularity preconditions on partial `ks.data.dmem`.
3. **Live `CoreBusStep` Commit & Stutter Simulation:**
   - `coreBusStep_commit_refines_kraken_byteStep1`: WriteBack commit advances `Bao1xKrakenRel`
     along one `byteStep1 .rv32im` step.
   - `coreBusStep_stutter_preserves_kraken_rel`: WriteBack stutter preserves `Bao1xKrakenRel`
     for the same Kraken state `ks`.
4. **Multi-Step `Eventually` Elimination (`coreTrace_sound_of_kraken_eventually_at_ra`):**
   For any live `CoreBusStep` trace satisfying `PipeGhostInv` and reaching `absPc = ra`
   (`RaOutside32 baseAddr img.size ra`) with no commits at `ra`, transfers every
   `Kraken.Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)` postcondition directly
   to the hardware architectural state at cycle `t`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs DecodeSpecs CoreStageSpecs CacheSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
  Rv32IsaSpec CoreInv CoreBridge CoreInvConcrete

/-! ## 1. Architectural State Correspondence (`regsAgree32`, `memAgrees32`, `Bao1xKrakenRel`) -/

/-- Register-file correspondence between Bao1x architectural registers (`Fin 32 → BitVec 32`)
and Kraken's `RegFile 32`. -/
@[expose] def regsAgree32 (hwRegs : Fin 32 → BitVec 32) (krRegs : Kraken.RISCV.RegFile 32) : Prop :=
  ∀ r : Kraken.RISCV.Reg, krRegs.get r = hwRegs r.toFin

/-- Byte-granular partial data-memory correspondence: every byte present in Kraken's partial
`Mem 32` agrees with Bao1x's total physical memory `PhysMem`. -/
@[expose] def memAgrees32 (hwMem : PhysMem) (krMem : Mem 32) : Prop :=
  ∀ (a : BitVec 32) (b : UInt8), krMem.get? a = some b → hwMem a = b.toBitVec

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Architectural coupling relation between a live Bao1x `(CoreWithRams, Bao1xBusEnvState,
PipeGhost)` snapshot and a `Kraken.RISCV.MachineState 32`. -/
structure Bao1xKrakenRel (s : CoreBridge.CoreWithRams) (env : Bao1xBusEnvState)
    (g : PipeGhost) (ks : Kraken.RISCV.MachineState 32) : Prop where
  regsEq : regsAgree32 g.archReg0 ks.data.regs
  memEq  : memAgrees32 g.archMem0 ks.data.dmem
  pcEq   : ks.pc = Int64.ofBitVec ((absPc s.1).zeroExtend 64)
  x0Zero : g.archReg0 ⟨0, by decide⟩ = 0#32

/-! ## 2. Private BitVec, `Int64`, Register, & Partial-Memory Monotonicity Helpers -/

private theorem int64_ofBitVec_zeroExtend_toNat (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat = x.toNat
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem int64_ofBitVec_zeroExtend_setWidth (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

private theorem int64_eq_ofBitVec_zeroExtend {t : Int64} (hlt : t.toUInt64.toNat < 2 ^ 32) :
    t = Int64.ofBitVec ((t.toBitVec.setWidth 32).zeroExtend 64) := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  have ht : t.toBitVec.toNat = t.toUInt64.toNat := rfl
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ht,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : t.toUInt64.toNat < 2 ^ 64)]

private theorem reg_ofBitVec5_toFin :
    ∀ x : BitVec 5, (Reg.ofBitVec5 x).toFin = ⟨x.toNat, x.isLt⟩ := by
  decide

private theorem reg_ofBitVec5_eq_x0_iff :
    ∀ x : BitVec 5, Reg.ofBitVec5 x = .x0 ↔ x.toNat = 0 := by
  decide

private theorem wordAlign32_eq_and_not3 (a : BitVec 32) :
    wordAlign32 a = a &&& ~~~3#32 := by
  rfl

private theorem regsAgree32_get_ofBitVec5 {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) (idx : BitVec 5) :
    kr.get (Reg.ofBitVec5 idx) = regs ⟨idx.toNat, idx.isLt⟩ := by
  rw [h (Reg.ofBitVec5 idx), reg_ofBitVec5_toFin]

private theorem regsAgree32_x0 {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) :
    regs ⟨0, by decide⟩ = 0#32 :=
  (h .x0).symm.trans (RegFile.get_x0 kr)

private theorem regsAgree32_set {regs : Fin 32 → BitVec 32} {kr : RegFile 32}
    (h : regsAgree32 regs kr) (rd5 : BitVec 5) (v : BitVec 32) :
    regsAgree32 (regFileWrite regs ⟨rd5.toNat, rd5.isLt⟩ v)
      (kr.set (Reg.ofBitVec5 rd5) v) := by
  intro r
  rw [RegFile.get_set, regFileWrite]
  have hEq : (Reg.ofBitVec5 rd5 = r) ↔ (r.toFin = ⟨rd5.toNat, rd5.isLt⟩) := by
    rw [← Reg.toFin_inj, reg_ofBitVec5_toFin, eq_comm]
  have hNz : (Reg.ofBitVec5 rd5 ≠ .x0) ↔ (rd5.toNat ≠ 0) :=
    not_congr (reg_ofBitVec5_eq_x0_iff rd5)
  split
  · rename_i hpos
    have hpos' : r.toFin = ⟨rd5.toNat, rd5.isLt⟩ ∧ rd5.toNat ≠ 0 :=
      ⟨hEq.mp hpos.1, hNz.mp hpos.2⟩
    split
    · rfl
    · rename_i hneg'; exact absurd hpos' hneg'
  · rename_i hneg
    have hneg' : ¬(r.toFin = ⟨rd5.toNat, rd5.isLt⟩ ∧ rd5.toNat ≠ 0) := fun hp =>
      hneg ⟨hEq.mpr hp.1, hNz.mpr hp.2⟩
    split
    · rename_i hpos'; exact absurd hpos' hneg'
    · exact h r

private theorem memAgrees32_writeByte_insert {hwMem : PhysMem} {krMem : Mem 32}
    (h : memAgrees32 hwMem krMem) (addr : BitVec 32) (val : BitVec 8) :
    memAgrees32 (hwMem.writeByte addr val) (krMem.insert addr (UInt8.ofBitVec val)) := by
  intro a b hg
  rw [Std.ExtHashMap.get?_eq_getElem?] at hg
  change (krMem.insert addr (UInt8.ofBitVec val))[a]? = some b at hg
  rw [Std.ExtHashMap.getElem?_insert] at hg
  by_cases ha : addr = a
  · subst ha
    simp only [beq_self_eq_true, ↓reduceIte] at hg
    cases hg
    simp [PhysMem.writeByte]
  · have hbf : (addr == a) = false := beq_false_of_ne ha
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hg
    simp only [PhysMem.writeByte, Ne.symm ha, ↓reduceIte]
    exact h a b (by rwa [Std.ExtHashMap.get?_eq_getElem?])

private theorem memAgrees32_writeMasked32 {hwMem : PhysMem} {krMem : Mem 32}
    (h : memAgrees32 hwMem krMem) (wa data : BitVec 32) (mask : BitVec 4) :
    memAgrees32 (hwMem.writeMasked32 wa data mask) (applyMaskedWord32 krMem wa data mask) := by
  unfold PhysMem.writeMasked32 applyMaskedWord32
  have step : ∀ (c : Bool) (hm : PhysMem) (km : Mem 32) (a : BitVec 32) (b : BitVec 8),
      memAgrees32 hm km →
      memAgrees32 (if c then hm.writeByte a b else hm)
        (if c then km.insert a (UInt8.ofBitVec b) else km) := by
    intro c hm km a b hab
    cases c
    · exact hab
    · exact memAgrees32_writeByte_insert hab a b
  exact step _ _ _ _ _ (step _ _ _ _ _ (step _ _ _ _ _ (step _ _ _ _ _ h)))

private def memSub (m0 m1 : Mem 32) : Prop :=
  ∀ (a : BitVec 32) (b : UInt8), m0.get? a = some b → m1.get? a = some b

private def padByte32 (mem0 : PhysMem) (m : Mem 32) (a : BitVec 32) : Mem 32 :=
  match m.get? a with
  | some _ => m
  | none   => m.insert a (UInt8.ofBitVec (mem0 a))

private theorem memSub_padByte32 (mem0 : PhysMem) (m : Mem 32) (a : BitVec 32) :
    memSub m (padByte32 mem0 m a) := by
  intro k b hk
  unfold padByte32
  cases h : m.get? a with
  | some _ => exact hk
  | none =>
    have hne : a ≠ k := by
      intro heq; subst heq; rw [h] at hk; cases hk
    rw [Std.ExtHashMap.get?_eq_getElem?] at hk ⊢
    change (m.insert a (UInt8.ofBitVec (mem0 a)))[k]? = some b
    rw [Std.ExtHashMap.getElem?_insert]
    have hbf : (a == k) = false := beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact hk

private theorem memAgrees32_padByte32 {mem0 : PhysMem} {m : Mem 32}
    (h : memAgrees32 mem0 m) (a : BitVec 32) :
    memAgrees32 mem0 (padByte32 mem0 m a) := by
  intro k b hk
  unfold padByte32 at hk
  cases hg : m.get? a with
  | some _ =>
    rw [hg] at hk
    exact h k b hk
  | none =>
    rw [hg] at hk
    rw [Std.ExtHashMap.get?_eq_getElem?] at hk
    change (m.insert a (UInt8.ofBitVec (mem0 a)))[k]? = some b at hk
    rw [Std.ExtHashMap.getElem?_insert] at hk
    by_cases heq : a = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hk
      cases hk; rfl
    · have hbf : (a == k) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hk
      exact h k b (by rwa [Std.ExtHashMap.get?_eq_getElem?])

private theorem get?_padByte32_self {mem0 : PhysMem} {m : Mem 32}
    (h : memAgrees32 mem0 m) (a : BitVec 32) :
    (padByte32 mem0 m a).get? a = some (UInt8.ofBitVec (mem0 a)) := by
  unfold padByte32
  cases hg : m.get? a with
  | some b =>
    have hb := h a b hg
    have : b = UInt8.ofBitVec (mem0 a) := by
      cases b; simp [hb]
    rw [hg, this]
  | none =>
    rw [Std.ExtHashMap.get?_eq_getElem?]
    change (m.insert a (UInt8.ofBitVec (mem0 a)))[a]? = _
    rw [Std.ExtHashMap.getElem?_insert_self]

private def padWord32 (mem0 : PhysMem) (m : Mem 32) (wa : BitVec 32) : Mem 32 :=
  let m0 := padByte32 mem0 m wa
  let m1 := padByte32 mem0 m0 (wa + 1#32)
  let m2 := padByte32 mem0 m1 (wa + 2#32)
  padByte32 mem0 m2 (wa + 3#32)

private theorem memSub_trans {m0 m1 m2 : Mem 32}
    (h01 : memSub m0 m1) (h12 : memSub m1 m2) : memSub m0 m2 :=
  fun a b h => h12 a b (h01 a b h)

private theorem memSub_padWord32 (mem0 : PhysMem) (m : Mem 32) (wa : BitVec 32) :
    memSub m (padWord32 mem0 m wa) :=
  memSub_trans (memSub_padByte32 mem0 m wa)
    (memSub_trans (memSub_padByte32 mem0 _ (wa + 1#32))
      (memSub_trans (memSub_padByte32 mem0 _ (wa + 2#32))
        (memSub_padByte32 mem0 _ (wa + 3#32))))

private theorem memAgrees32_padWord32 {mem0 : PhysMem} {m : Mem 32}
    (h : memAgrees32 mem0 m) (wa : BitVec 32) :
    memAgrees32 mem0 (padWord32 mem0 m wa) :=
  memAgrees32_padByte32
    (memAgrees32_padByte32
      (memAgrees32_padByte32 (memAgrees32_padByte32 h wa) (wa + 1#32))
      (wa + 2#32))
    (wa + 3#32)

public theorem bv8_append4_assoc (b3 b2 b1 b0 : BitVec 8) :
    b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  grind

private theorem readWord32?_padWord32 {mem0 : PhysMem} {m : Mem 32}
    (h : memAgrees32 mem0 m) (wa : BitVec 32) :
    readWord32? (padWord32 mem0 m wa) wa = some (mem0.readWord32 wa) := by
  let m0 := padByte32 mem0 m wa
  let m1 := padByte32 mem0 m0 (wa + 1#32)
  let m2 := padByte32 mem0 m1 (wa + 2#32)
  let m3 := padByte32 mem0 m2 (wa + 3#32)
  have ha0 : memAgrees32 mem0 m0 := memAgrees32_padByte32 h wa
  have ha1 : memAgrees32 mem0 m1 := memAgrees32_padByte32 ha0 (wa + 1#32)
  have ha2 : memAgrees32 mem0 m2 := memAgrees32_padByte32 ha1 (wa + 2#32)
  have hg0 : m3.get? wa = some (UInt8.ofBitVec (mem0 wa)) :=
    memSub_padByte32 mem0 m2 (wa + 3#32) _ _
      (memSub_padByte32 mem0 m1 (wa + 2#32) _ _
        (memSub_padByte32 mem0 m0 (wa + 1#32) _ _ (get?_padByte32_self h wa)))
  have hg1 : m3.get? (wa + 1#32) = some (UInt8.ofBitVec (mem0 (wa + 1#32))) :=
    memSub_padByte32 mem0 m2 (wa + 3#32) _ _
      (memSub_padByte32 mem0 m1 (wa + 2#32) _ _ (get?_padByte32_self ha0 (wa + 1#32)))
  have hg2 : m3.get? (wa + 2#32) = some (UInt8.ofBitVec (mem0 (wa + 2#32))) :=
    memSub_padByte32 mem0 m2 (wa + 3#32) _ _ (get?_padByte32_self ha1 (wa + 2#32))
  have hg3 : m3.get? (wa + 3#32) = some (UInt8.ofBitVec (mem0 (wa + 3#32))) :=
    get?_padByte32_self ha2 (wa + 3#32)
  change readWord32? m3 wa = some (mem0.readWord32 wa)
  unfold readWord32? PhysMem.readWord32
  rw [hg0, hg1, hg2, hg3]
  exact congrArg some (bv8_append4_assoc _ _ _ _)

private theorem mapM_id_mono {α : Type} {f g : Nat → Option α}
    (hfg : ∀ i v, f i = some v → g i = some v) :
    ∀ (xs : List Nat) (ys : List α), (xs.map f).mapM id = some ys → (xs.map g).mapM id = some ys
  | [], _, h => h
  | x :: xs, ys, h => by
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind] at h ⊢
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some v =>
      rw [hfx] at h
      rw [hfg x v hfx]
      cases hrest : (xs.map f).mapM id with
      | none => rw [hrest] at h; cases h
      | some vs =>
        rw [hrest] at h
        rw [mapM_id_mono hfg xs vs hrest]
        exact h

private theorem mem_loadInt_mono {m0 m1 : Mem 32} (hSub : memSub m0 m1)
    (a : BitVec 32) (n : Nat) {v : Int} (h : Mem.loadInt m0 a n = some v) :
    Mem.loadInt m1 a n = some v := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h ⊢
  cases hlb : ((List.range n).map (fun i => m0.get? (a + BitVec.ofNat 32 i))).mapM id with
  | none => rw [hlb] at h; cases h
  | some bs =>
    rw [hlb] at h
    have hlb1 := mapM_id_mono (fun i b hb => hSub (a + BitVec.ofNat 32 i) b hb)
      (List.range n) bs hlb
    rw [hlb1]; exact h

private theorem mem_storeInt_mono {m0 m1 : Mem 32} (hSub : memSub m0 m1)
    (a : BitVec 32) (n : Nat) (v : Int) :
    memSub (Mem.storeInt m0 a n v) (Mem.storeInt m1 a n v) := by
  intro k b hk
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def] at hk ⊢
  rw [Std.ExtHashMap.get?_eq_getElem?] at hk ⊢
  simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hk ⊢
  cases hAt : ((Int.toBytes n v).At a)[k]? with
  | some b' =>
    rw [hAt] at hk
    simpa using hk
  | none =>
    rw [hAt] at hk
    simp only [Option.none_or] at hk ⊢
    rw [← Std.ExtHashMap.get?_eq_getElem?] at hk ⊢
    exact hSub k b hk

private theorem machineData_load_dmem_mono (addr : BitVec 32) (mw : MemWidth)
    {d0 d1 : MachineData 32} (hRegs : d0.regs = d1.regs) (hSub : memSub d0.dmem d1.dmem)
    {ret0 ret1 : mw.type → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 Q1 : MachineState 32 → Prop}
    (hret : ∀ v s0 s1, s0.regs = s1.regs → memSub s0.dmem s1.dmem →
      (ret0 v s0).All Q0 → (ret1 v s1).All Q1)
    (h : (d0.load addr mw ret0).All Q0) :
    (d1.load addr mw ret1).All Q1 := by
  unfold MachineData.load at h ⊢
  split at h
  · exact False.elim h
  · rename_i hnal
    simp only [hnal]
    have hCore : (match Mem.loadInt d0.dmem addr mw.bytes with
        | some i => ret0 (BitVec.ofInt mw.bits i) d0
        | none => .nonmem_load d0.dmem addr mw.bytes
            fun bs dmem => ret0 (.ofBytes mw.bits bs) { d0 with dmem }).All Q0 →
        (match Mem.loadInt d1.dmem addr mw.bytes with
        | some i => ret1 (BitVec.ofInt mw.bits i) d1
        | none => .nonmem_load d1.dmem addr mw.bytes
            fun bs dmem => ret1 (.ofBytes mw.bits bs) { d1 with dmem }).All Q1 := by
      intro h0
      cases hld : Mem.loadInt d0.dmem addr mw.bytes with
      | none => rw [hld] at h0; exact False.elim h0
      | some v =>
        rw [hld] at h0
        rw [mem_loadInt_mono hSub addr mw.bytes hld]
        exact hret _ d0 d1 hRegs hSub h0
    unfold Kraken.require_access at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hs; simp only [hs, ↓reduceDIte]; exact hCore h
    · rename_i hs; simp only [hs, ↓reduceDIte]; exact hCore h

private theorem machineData_store_dmem_mono (addr : BitVec 32) {mw : MemWidth} (v : mw.type)
    {d0 d1 : MachineData 32} (hRegs : d0.regs = d1.regs) (hSub : memSub d0.dmem d1.dmem)
    {ret0 ret1 : MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 Q1 : MachineState 32 → Prop}
    (hret : ∀ s0 s1, s0.regs = s1.regs → memSub s0.dmem s1.dmem →
      (ret0 s0).All Q0 → (ret1 s1).All Q1)
    (h : (d0.store addr v ret0).All Q0) :
    (d1.store addr v ret1).All Q1 := by
  unfold MachineData.store at h ⊢
  split at h
  · exact False.elim h
  · rename_i hnal
    simp only [hnal]
    have hCore : (match Mem.loadInt d0.dmem addr mw.bytes with
        | some _ => ret0 { d0 with dmem := Mem.storeInt d0.dmem addr mw.bytes v.toInt }
        | none => .nonmem_store d0.dmem addr (v.toBytes mw.bytes)
            fun dmem => ret0 { d0 with dmem }).All Q0 →
        (match Mem.loadInt d1.dmem addr mw.bytes with
        | some _ => ret1 { d1 with dmem := Mem.storeInt d1.dmem addr mw.bytes v.toInt }
        | none => .nonmem_store d1.dmem addr (v.toBytes mw.bytes)
            fun dmem => ret1 { d1 with dmem }).All Q1 := by
      intro h0
      cases hld : Mem.loadInt d0.dmem addr mw.bytes with
      | none => rw [hld] at h0; exact False.elim h0
      | some i =>
        rw [hld] at h0
        rw [mem_loadInt_mono hSub addr mw.bytes hld]
        exact hret { d0 with dmem := Mem.storeInt d0.dmem addr mw.bytes v.toInt }
          { d1 with dmem := Mem.storeInt d1.dmem addr mw.bytes v.toInt }
          hRegs (mem_storeInt_mono hSub addr mw.bytes v.toInt) h0
    unfold Kraken.require_access at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hs; simp only [hs, ↓reduceDIte]; exact hCore h
    · rename_i hs; simp only [hs, ↓reduceDIte]; exact hCore h

private theorem opInterp_dmem_mono [Kraken.Labels] (op : Operation) (p : Std.Rco Int64)
    {d0 d1 : MachineData 32}
    (hRegs : d0.regs = d1.regs) (hSub : memSub d0.dmem d1.dmem)
    {next0 next1 : MachineData 32 → Kraken.RISCV.Effects 32}
    {jmp0 jmp1 : Int64 → MachineData 32 → Kraken.RISCV.Effects 32}
    {Q0 Q1 : MachineState 32 → Prop}
    (hNext : ∀ s0 s1, s0.regs = s1.regs → memSub s0.dmem s1.dmem →
      (next0 s0).All Q0 → (next1 s1).All Q1)
    (hJmp : ∀ t s0 s1, s0.regs = s1.regs → memSub s0.dmem s1.dmem →
      (jmp0 t s0).All Q0 → (jmp1 t s1).All Q1)
    (h : (op.interp .rv32im p d0 next0 jmp0).All Q0) :
    (op.interp .rv32im p d1 next1 jmp1).All Q1 := by
  rcases d0 with ⟨regs0, dmem0, csrs0⟩
  rcases d1 with ⟨regs1, dmem1, csrs1⟩
  dsimp only at hRegs hSub h ⊢
  subst hRegs
  cases op <;> dsimp only [Operation.interp, MachineData.setReg, MemExpr.eval,
    Config.rv32im, Config.bits, Xlen.bits] at h ⊢
  all_goals first
    | (refine hNext { regs := _, dmem := dmem0, csrs := csrs0 }
        { regs := _, dmem := dmem1, csrs := csrs1 } rfl hSub h)
    | (refine hJmp _ { regs := _, dmem := dmem0, csrs := csrs0 }
        { regs := _, dmem := dmem1, csrs := csrs1 } rfl hSub h)
    | exact False.elim h
    | (rename_i _ _ shamt
       cases hdec : decide (shamt < 32) <;> simp only [hdec] at h ⊢
       · exact False.elim h
       · exact hNext { regs := _, dmem := dmem0, csrs := csrs0 }
           { regs := _, dmem := dmem1, csrs := csrs1 } rfl hSub h)
    | (split at h <;> rename_i hb <;>
       first
       | exact False.elim h
       | (simp only [hb]
          exact hJmp _ { regs := _, dmem := dmem0, csrs := csrs0 }
            { regs := _, dmem := dmem1, csrs := csrs1 } rfl hSub h)
       | (simp only [hb]
          exact hNext { regs := _, dmem := dmem0, csrs := csrs0 }
            { regs := _, dmem := dmem1, csrs := csrs1 } rfl hSub h))
    | (refine machineData_load_dmem_mono _ _
        (d0 := ⟨regs0, dmem0, csrs0⟩) (d1 := ⟨regs0, dmem1, csrs1⟩)
        rfl hSub ?_ h;
       intro v s0 s1 hr hs h0
       exact hNext { s0 with regs := s0.regs.set _ _ }
         { s1 with regs := s1.regs.set _ _ } (by simp [hr]) hs h0)
    | exact machineData_store_dmem_mono _ _
        (d0 := ⟨regs0, dmem0, csrs0⟩) (d1 := ⟨regs0, dmem1, csrs1⟩)
        rfl hSub hNext h

private theorem readU32LE_eq_readWord32 {codeMem : PhysMem} {baseAddr pc : BitVec 32}
    {img : ByteArray}
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hGe : baseAddr.toNat ≤ pc.toNat)
    (h4 : (pc.toNat - baseAddr.toNat) + 4 ≤ img.size) :
    readU32LE img (pc.toNat - baseAddr.toNat) = codeMem.readWord32 pc := by
  let off := pc.toNat - baseAddr.toNat
  have hnw := hM2.no_wrap
  have hByte : ∀ k < 4, (byteAt img (off + k)).toBitVec = codeMem (pc + BitVec.ofNat 32 k) := by
    intro k hk
    have hlt : off + k < img.size := by omega
    have hAddr : pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hAddr, hImg (off + k) hlt]
    simp [byteAt, hlt]
  unfold readU32LE PhysMem.readWord32
  have h0 := hByte 0 (by decide); simp only [Nat.add_zero, BitVec.add_zero] at h0
  rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
  exact bv8_append4_assoc _ _ _ _

private theorem byteStep1_rv32im_unpack {img : ByteArray} {baseAddr : BitVec 32}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hIn : pcInImage baseAddr img.size ks.pc)
    (hAl : ks.pc.toUInt64.toNat % 4 = 0)
    (hStep : byteStep1 .rv32im img baseAddr ks Q) :
    let off := ks.pc.toUInt64.toNat - baseAddr.toNat
    off + 4 ≤ img.size ∧
    ∃ ins, decode32 .RV32 (readU32LE img off) = some ins ∧
      (execDecoded .rv32im ks 4 ins .done).All Q := by
  unfold byteStep1 stepB at hStep
  simp only [hIn, Config.rv32im, Config.ialign, Bool.false_eq_true, ↓reduceIte, hAl] at hStep
  split at hStep
  · split at hStep
    · split at hStep
      · rename_i h4
        cases hdec : decode32 .RV32 (readU32LE img (ks.pc.toUInt64.toNat - baseAddr.toNat)) with
        | none => rw [hdec] at hStep; exact False.elim hStep
        | some ins => rw [hdec] at hStep; exact ⟨h4, ins, hdec, hStep⟩
      · exact False.elim hStep
    · exact False.elim hStep
  · exact False.elim hStep

private theorem pc_getLsbD0_of_mod4 {pc : BitVec 32} (hAl : pc.toNat % 4 = 0) :
    pc.getLsbD 0 = false := by
  change pc.toNat.testBit 0 = false
  rw [Nat.testBit_zero]
  have : pc.toNat % 2 = 0 := by omega
  simp [this]

public theorem pc_mod4_of_extract02 {pc : BitVec 32} (h : pc.extractLsb' 0 2 = 0#2) :
    pc.toNat % 4 = 0 := by
  have hn := congrArg BitVec.toNat h
  simpa [BitVec.extractLsb'_toNat] using hn

private theorem pcInImage_of_inM2_addrInRange {baseAddr pc : BitVec 32} {sz : Nat}
    (hM2 : InM2Aperture baseAddr sz) (hRange : AddrInRange baseAddr sz pc) :
    pcInImage baseAddr sz (Int64.ofBitVec (pc.zeroExtend 64)) := by
  have hnw := hM2.no_wrap
  refine ⟨by omega, ?_, ?_⟩
  · rw [int64_ofBitVec_zeroExtend_toNat]; exact hRange.1
  · rw [int64_ofBitVec_zeroExtend_toNat]; exact hRange.2

private theorem addrInRange_of_pcInImage {baseAddr pc : BitVec 32} {sz : Nat}
    (hIn : pcInImage baseAddr sz (Int64.ofBitVec (pc.zeroExtend 64))) :
    AddrInRange baseAddr sz pc := by
  rcases hIn with ⟨_, hLo, hHi⟩
  rw [int64_ofBitVec_zeroExtend_toNat] at hLo hHi
  exact ⟨hLo, hHi⟩

private theorem not_pcInImage_of_raOutside32 {baseAddr ra : BitVec 32} {sz : Nat}
    (hOut : RaOutside32 baseAddr sz ra) :
    ¬ pcInImage baseAddr sz (Int64.ofBitVec (ra.zeroExtend 64)) := by
  intro hIn
  exact hOut.not_in_range (addrInRange_of_pcInImage hIn)

/-! ## 3. One-Step Datapath → `Kraken.RISCV.byteStep1 .rv32im` Simulation -/

/-- **One-Step Datapath Simulation (`instExec_refines_kraken_byteStep1`):**
Every live Bao1x datapath step (`InstExecMatchesDatapath`) for a 4-byte-aligned instruction
inside `[baseAddr, baseAddr + img.size)` (`InM2Aperture`) simulates
`Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q` across all RV32IM instructions. -/
theorem instExec_refines_kraken_byteStep1
    (img : ByteArray) (baseAddr pc inst : BitVec 32)
    (codeMem : PhysMem) (regs0 : Fin 32 → BitVec 32) (mem0 : PhysMem)
    (rd : Fin 32) (wbData nextPc : BitVec 32) (mem' : PhysMem)
    (ks : Kraken.RISCV.MachineState 32) (Q : Kraken.RISCV.MachineState 32 → Prop)
    (hImg : PhysMemHasBytes codeMem baseAddr img)
    (hM2 : InM2Aperture baseAddr img.size)
    (hFetch : codeMem.readWord32 pc = inst)
    (hRange : AddrInRange baseAddr img.size pc)
    (hAligned : pc.toNat % 4 = 0)
    (hExec : InstExecMatchesDatapath pc inst regs0 mem0 rd wbData nextPc mem')
    (hRegs : regsAgree32 regs0 ks.data.regs)
    (hMem : memAgrees32 mem0 ks.data.dmem)
    (hPc : ks.pc = Int64.ofBitVec (pc.zeroExtend 64))
    (hKrStep : Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q) :
    ∃ ks', Q ks' ∧
      regsAgree32 (regFileWrite regs0 rd wbData) ks'.data.regs ∧
      memAgrees32 mem' ks'.data.dmem ∧
      ks'.pc = Int64.ofBitVec (nextPc.zeroExtend 64) := by
  have hIn : pcInImage baseAddr img.size ks.pc := by
    rw [hPc]; exact pcInImage_of_inM2_addrInRange hM2 hRange
  have hAlKs : ks.pc.toUInt64.toNat % 4 = 0 := by
    rw [hPc, int64_ofBitVec_zeroExtend_toNat]; exact hAligned
  obtain ⟨h4, ins, hdecImg, hexec⟩ := byteStep1_rv32im_unpack hIn hAlKs hKrStep
  have hPcNat : ks.pc.toUInt64.toNat = pc.toNat := by
    rw [hPc, int64_ofBitVec_zeroExtend_toNat]
  rw [hPcNat] at h4 hdecImg
  have hWordEq : readU32LE img (pc.toNat - baseAddr.toNat) = inst :=
    (readU32LE_eq_readWord32 hImg hM2 hRange.1 h4).trans hFetch
  have hdec : decode32 .RV32 inst = some ins := by rwa [← hWordEq]
  let c := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl
  let rs1 := regs0 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩
  let rs2 := regs0 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩
  let srcOut := evalQFns AluBranchShift.srcPluginFn
    (0#1, rs1, rs2, pc, inst.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
     c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
  let wa : BitVec 32 := wordAlign32 srcOut.2.2.1
  let dmemFull : Mem 32 := padWord32 mem0 ks.data.dmem wa
  let sFull : Kraken.RISCV.MachineData 32 := { ks.data with dmem := dmemFull }
  have hSubFull : memSub ks.data.dmem dmemFull := memSub_padWord32 mem0 ks.data.dmem wa
  have hAgreeFull : memAgrees32 mem0 dmemFull := memAgrees32_padWord32 hMem wa
  let nextPc64 : Int64 := Int64.ofBitVec ((pc + 4#32).zeroExtend 64)
  let p : Std.Rco Int64 := ⟨ks.pc, nextPc64⟩
  let Q1 : Kraken.RISCV.MachineState 32 → Prop := fun ks1 =>
    ∃ ks0, Q ks0 ∧ ks0.pc = ks1.pc ∧ ks0.data.regs = ks1.data.regs ∧
      memSub ks0.data.dmem ks1.data.dmem
  let next1 (d' : MachineData 32) : Kraken.RISCV.Effects 32 := .done ⟨d', nextPc64⟩
  let jmp32 (t32 : BitVec 32) (d' : MachineData 32) : Kraken.RISCV.Effects 32 :=
    .done ⟨d', Int64.ofBitVec (t32.zeroExtend 64)⟩
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hNextPcEq :
      Int64.ofBitVec (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 4).zeroExtend 64) =
        nextPc64 := by
    rw [hPc, int64_ofBitVec_zeroExtend_setWidth]
  have hexec' : (ins.op.interp .rv32im p ks.data
      (fun d' => .done ⟨d', nextPc64⟩)
      (fun tgt d' =>
        let tgtWord : BitVec 32 := tgt.toBitVec.setWidth 32
        if tgtWord.toNat % 4 = 0 then
          .done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
        else .gp_unaligned tgtWord 4)).All Q := by
    dsimp only [execDecoded, Instr.interp, Config.rv32im, Config.bits, Config.ialign,
      Xlen.bits, Kraken.Effects.All] at hexec
    simp only [hNextPcEq] at hexec
    exact hexec
  have hMono : (ins.op.interp .rv32im p sFull next1
      (fun t s' => jmp32 (t.toBitVec.setWidth 32) s')).All Q1 := by
    refine opInterp_dmem_mono ins.op p (d0 := ks.data) (d1 := sFull) rfl hSubFull ?_ ?_ hexec'
    · intro s0 s1 hr hs hQ
      exact ⟨⟨s0, nextPc64⟩, hQ, rfl, hr, hs⟩
    · intro tgt s0 s1 hr hs hJ
      dsimp only at hJ
      by_cases hal : (tgt.toBitVec.setWidth 32).toNat % 4 = 0
      · simp only [hal, ↓reduceIte] at hJ
        exact ⟨⟨s0, Int64.ofBitVec ((tgt.toBitVec.setWidth 32).zeroExtend 64)⟩, hJ, rfl, hr, hs⟩
      · simp only [hal, ↓reduceIte] at hJ; exact False.elim hJ
  have hRs1Eq : sFull.regs.get (Reg.ofBitVec5 (inst.extractLsb' 15 5)) = rs1 :=
    regsAgree32_get_ofBitVec5 hRegs (inst.extractLsb' 15 5)
  have hRs2Eq : sFull.regs.get (Reg.ofBitVec5 (inst.extractLsb' 20 5)) = rs2 :=
    regsAgree32_get_ofBitVec5 hRegs (inst.extractLsb' 20 5)
  have hMemMapped : bao1xMemWordMapped inst pc sFull := by
    unfold bao1xMemWordMapped bao1xMemWordMappedOfCtrl
    dsimp only
    rw [hRs1Eq, hRs2Eq]
    intro _ _
    have hWaEq : srcOut.2.2.1 &&& ~~~3#32 = wa := (wordAlign32_eq_and_not3 _).symm
    rw [hWaEq, readWord32?_padWord32 hMem wa]
    rfl
  have hDpEq := bao1x_datapath_eq_kraken_rv32im inst ins p pc sFull next1 jmp32 hdec
    (by dsimp only [p]; rw [hPc, int64_ofBitVec_zeroExtend_setWidth])
    (by dsimp only [p, nextPc64]; rw [int64_ofBitVec_zeroExtend_setWidth])
    (pc_getLsbD0_of_mod4 hAligned) hMemMapped
  rw [← hDpEq] at hMono
  rcases hExec with ⟨hBare, hExecBody⟩
  have hEnvNone :
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.envCtrl = .none :=
    hBare.2.2.2.2.2.2.2.2.1
  have hIsCsr0 : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.isCsr = 0#1 :=
    hBare.2.2.1
  have hMemMgmt0 :
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memMgmt = 0#1 :=
    hBare.2.2.2.2.2.1
  have hMemLA : (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn = 1#1 →
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memLrsc = 0#1 ∧
      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memAmo = 0#1 :=
    hBare.2.2.2.2.1
  have hNoA :
      ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn == 1#1 &&
        ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memLrsc == 1#1 ||
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memAmo == 1#1)) =
      false := by
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn with
      h0 | h1
    · rw [h0]; rfl
    · obtain ⟨hl, ha⟩ := hMemLA h1; rw [h1, hl, ha]; rfl
  unfold bao1xDatapathStep bao1xDatapathStepOfCtrl at hMono
  dsimp only at hMono hExecBody
  rw [hIsCsr0, hMemMgmt0, hNoA, hEnvNone] at hMono
  simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hMono
  rw [hRs1Eq, hRs2Eq] at hMono
  rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memEn with
    hMem0 | hMem1
  · -- Non-memory instructions (all 41 RV32IM ALU / branch / jump / shift / mul / div / fence ops)
    simp only [hMem0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hExecBody
    simp only [hMem0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hMono
    rcases hExecBody with ⟨hRdEq, hWbEq, hNpcEq, hMemEq⟩
    let s' : MachineData 32 :=
      if (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.rfWe == 1#1 then
        { sFull with regs := sFull.regs.set (Reg.ofBitVec5 (inst.extractLsb' 7 5)) wbData }
      else sFull
    have hS' : regsAgree32 (regFileWrite regs0 rd wbData) s'.regs ∧ s'.dmem = dmemFull := by
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.rfWe with
        hWe0 | hWe1
      · simp only [hWe0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hRdEq
        refine ⟨?_, ?_⟩
        · dsimp only [s']
          simp only [hWe0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
            hRdEq, regFileWrite_x0]
          exact hRegs
        · dsimp only [s']
          simp only [hWe0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rfl
      · simp only [hWe1, ↓reduceIte] at hRdEq
        refine ⟨?_, ?_⟩
        · dsimp only [s']
          simp only [hWe1, beq_self_eq_true, ↓reduceIte, hRdEq]
          exact regsAgree32_set hRegs (inst.extractLsb' 7 5) wbData
        · dsimp only [s']
          simp only [hWe1, beq_self_eq_true, ↓reduceIte]
          rfl
    have hWbEq' :
        (if ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.isMul == 1#1) = true
        then
          Rv32DatapathRef.mul3StageEval (MulOp.ofQ (inst.extractLsb' 12 2)) rs1 rs2
        else evalQFns AluBranchShift.memResultMuxFn
          (({ memValid := 1#1,
              shCtrl :=
                (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.shiftCtrl,
              isDiv := (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.isDiv,
              isCsr := 0#1,
              shiftRight := evalQFns AluBranchShift.shiftStage1Fn
                (({ shCtrl :=
                      (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.shiftCtrl,
                    src1 := srcOut.1, shamt := srcOut.2.1.extractLsb' 0 5 } :
                  AluBranchShift.ShiftStage1In)).toQ,
              exRfData := evalQFns AluBranchShift.intAluFn
                ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.aluCtrl.toQ,
                 (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.aluBwCtrl.toQ,
                 srcOut, ()),
              divResult := DatapathIsaSpecs.divRun (inst.extractLsb' 13 1)
                (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.isRs1Signed
                rs1 rs2,
              csrRead := 0#32 } : AluBranchShift.MemResultMuxIn)).toQ) = wbData := by
      rw [hWbEq]
      rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.isMul with
        hM0 | hM1
      · simp [hM0, srcOut, c, rs1, rs2]
      · simp [hM1, rs1, rs2]
    dsimp only [srcOut, c] at hWbEq'
    rw [hWbEq'] at hMono
    by_cases hBr : (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
        ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl.toQ,
         0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25,
         evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, inst.extractLsb' 7 25,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
           (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess, ()),
         ()))).branchDo = 1#1
    · have hBr' : (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
          ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl.toQ,
           0#1, 0#1, regs0 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩,
           pc.extractLsb' 1 31, inst.extractLsb' 7 25,
           evalQFns AluBranchShift.srcPluginFn (0#1,
             regs0 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩,
             regs0 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩,
             pc, inst.extractLsb' 7 25,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess, ()),
           ()))).branchDo = 1#1 := hBr
      simp only [hBr', ↓reduceIte] at hNpcEq
      simp only [hBr, beq_self_eq_true, ↓reduceIte, jmp32] at hMono
      have hDone : Q1 ⟨s', Int64.ofBitVec (nextPc.zeroExtend 64)⟩ := by
        rw [hNpcEq]
        split at hMono
        · split at hMono
          · exact False.elim hMono
          · exact hMono
        · exact hMono
      rcases hDone with ⟨ks0, hQ0, hPc0, hR0, hM0⟩
      refine ⟨ks0, hQ0, ?_, ?_, ?_⟩
      · rw [hR0]; exact hS'.1
      · rw [hMemEq]; exact fun a b hg => hAgreeFull a b (hS'.2 ▸ hM0 a b hg)
      · exact hPc0
    · have hBr' : (AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
          ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl.toQ,
           0#1, 0#1, regs0 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩,
           pc.extractLsb' 1 31, inst.extractLsb' 7 25,
           evalQFns AluBranchShift.srcPluginFn (0#1,
             regs0 ⟨(inst.extractLsb' 15 5).toNat, (inst.extractLsb' 15 5).isLt⟩,
             regs0 ⟨(inst.extractLsb' 20 5).toNat, (inst.extractLsb' 20 5).isLt⟩,
             pc, inst.extractLsb' 7 25,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess, ()),
           ()))).branchDo ≠ 1#1 := hBr
      have hBrF : ((AluBranchShift.BranchOut.ofQ (evalQFns AluBranchShift.branchUnitFn
          ((Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.branchCtrl.toQ,
           0#1, 0#1, rs1, pc.extractLsb' 1 31, inst.extractLsb' 7 25,
           evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, inst.extractLsb' 7 25,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
             (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess, ()),
           ()))).branchDo == 1#1) = false := beq_false_of_ne hBr
      simp only [hBr', ↓reduceIte] at hNpcEq
      simp only [hBrF, Bool.false_eq_true, ↓reduceIte, next1, Kraken.Effects.All] at hMono
      rcases hMono with ⟨ks0, hQ0, hPc0, hR0, hM0⟩
      refine ⟨ks0, hQ0, ?_, ?_, ?_⟩
      · rw [hR0]; exact hS'.1
      · rw [hMemEq]; exact fun a b hg => hAgreeFull a b (hS'.2 ▸ hM0 a b hg)
      · rw [hPc0, hNpcEq]
  · -- Memory instructions (LB, LH, LW, LBU, LHU, SB, SH, SW)
    simp only [hMem1, ↓reduceIte] at hExecBody
    simp only [hMem1, beq_self_eq_true, ↓reduceIte] at hMono
    rcases hExecBody with ⟨hMis0, _, hNpcEq, hLsBody⟩
    have hMisF : (Lsu.lsuIsMisalignedMod.eval (srcOut.2.2.1.extractLsb' 0 2,
        (inst.extractLsb' 12 3).extractLsb' 0 2, ()) != 0#1) = false := by
      have hMis0' : Lsu.lsuIsMisalignedMod.eval (srcOut.2.2.1.extractLsb' 0 2,
          (inst.extractLsb' 12 3).extractLsb' 0 2, ()) = 0#1 := hMis0
      rw [hMis0']; decide
    dsimp only [srcOut, c] at hMisF
    simp only [hMisF, Bool.false_eq_true, ↓reduceIte] at hMono
    have hWaEq : (evalQFns AluBranchShift.srcPluginFn (0#1, rs1, rs2, pc, inst.extractLsb' 7 25,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src1Ctrl.toQ,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2Ctrl.toQ,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.src2ForceZero,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcLessUns,
        (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.srcUseSubLess,
        ())).2.2.1 &&& ~~~3#32 = wa := (wordAlign32_eq_and_not3 _).symm
    rcases bv1_cases (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.memWr with
      hWr0 | hWr1
    · -- Loads (LB, LH, LW, LBU, LHU)
      simp only [hWr0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hLsBody
      simp only [hWr0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hMono
      rcases hLsBody with ⟨hRdEq, hWbEq, hMemEq⟩
      have hReq : (match readWord32? sFull.dmem wa with
          | some memWord =>
            next1 { sFull with regs :=
              (if (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.rfWe == 1#1
              then
                sFull.regs.set (Reg.ofBitVec5 (inst.extractLsb' 7 5))
                  (Lsu.lsuLoadFormatMod.eval (memWord, srcOut.2.2.1.extractLsb' 0 2,
                    inst.extractLsb' 12 3, ()))
              else sFull.regs) }
          | none => .unimplemented "bao1xDatapathStep: unmapped word").All Q1 := by
        rw [hWaEq] at hMono
        unfold Kraken.require_access at hMono
        dsimp only at hMono
        split at hMono <;> exact hMono
      rw [show sFull.dmem = dmemFull from rfl, readWord32?_padWord32 hMem wa] at hReq
      dsimp only [next1, Kraken.Effects.All] at hReq
      rcases hReq with ⟨ks0, hQ0, hPc0, hR0, hM0⟩
      refine ⟨ks0, hQ0, ?_, ?_, ?_⟩
      · rw [hR0, ← hWbEq]
        rcases bv1_cases
          (Decode.Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval inst)).ctrl.rfWe with
          hWe0 | hWe1
        · simp only [hWe0, show (0#1 : BitVec 1) ≠ 1#1 by decide, ↓reduceIte] at hRdEq
          simp only [hWe0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
            hRdEq, regFileWrite_x0]
          exact hRegs
        · simp only [hWe1, ↓reduceIte] at hRdEq
          simp only [hWe1, beq_self_eq_true, ↓reduceIte, hRdEq]
          exact regsAgree32_set hRegs (inst.extractLsb' 7 5) wbData
      · rw [hMemEq]; exact fun a b hg => hAgreeFull a b (hM0 a b hg)
      · rw [hPc0, hNpcEq]
    · -- Stores (SB, SH, SW)
      simp only [hWr1, ↓reduceIte] at hLsBody
      simp only [hWr1, beq_self_eq_true, ↓reduceIte] at hMono
      rcases hLsBody with ⟨hRdEq, hMemEq⟩
      have hReq : (next1 { sFull with dmem :=
          (applyMaskedWord32 sFull.dmem wa
            (Lsu.lsuStoreAlignMod.eval ((inst.extractLsb' 12 3).extractLsb' 0 2, rs2, ()))
            (Lsu.lsuByteMaskMod.eval (srcOut.2.2.1.extractLsb' 0 2,
              (inst.extractLsb' 12 3).extractLsb' 0 2, ()))) }).All Q1 := by
        rw [hWaEq] at hMono
        unfold Kraken.require_access at hMono
        dsimp only at hMono
        split at hMono <;> exact hMono
      dsimp only [next1, Kraken.Effects.All] at hReq
      rcases hReq with ⟨ks0, hQ0, hPc0, hR0, hM0⟩
      refine ⟨ks0, hQ0, ?_, ?_, ?_⟩
      · rw [hR0, hRdEq, regFileWrite_x0]; exact hRegs
      · rw [hMemEq]
        have hStoreAgree := memAgrees32_writeMasked32 hAgreeFull wa
          (Lsu.lsuStoreAlignMod.eval ((inst.extractLsb' 12 3).extractLsb' 0 2, rs2, ()))
          (Lsu.lsuByteMaskMod.eval (srcOut.2.2.1.extractLsb' 0 2,
            (inst.extractLsb' 12 3).extractLsb' 0 2, ()))
        exact fun a b hg => hStoreAgree a b (hM0 a b hg)
      · rw [hPc0, hNpcEq]

/-! ## 4. Live `CoreBusStep` Commit & Stutter Refinement Theorems -/

/-- **Live `CoreBusStep` WriteBack Commit Simulation
(`coreBusStep_commit_refines_kraken_byteStep1`):**
Whenever `PipeGhostInv` holds before and after a live `CoreBusStep` with a WriteBack retirement
(`(coreWbCommit s.1).fire = 1#1`) inside `[baseAddr, baseAddr + img.size)`, the hardware transition
simulates one `Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q` step and preserves
`Bao1xKrakenRel`. -/
theorem coreBusStep_commit_refines_kraken_byteStep1
    (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g g' : PipeGhost)
    (ks : Kraken.RISCV.MachineState 32) (Q : Kraken.RISCV.MachineState 32 → Prop)
    (hM2 : InM2Aperture baseAddr img.size)
    (hInv : PipeGhostInv img baseAddr s env g)
    (hInv' : PipeGhostInv img baseAddr s' env' g')
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hCommit : qget((coreWbCommit s.1) .fire) = 1#1)
    (hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
    (hHadExc' : qget((cpuCsrTrap s'.1) .micro.excPipe.hadException) = 0#1)
    (hExcValids' : qget((cpuCsrTrap s'.1) .micro.excPipe.excValids) = 0#4)
    (hRange : AddrInRange baseAddr img.size (absPc s.1))
    (hRel : Bao1xKrakenRel s env g ks)
    (hKrStep : Kraken.RISCV.byteStep1 .rv32im img baseAddr ks Q) :
    ∃ ks', Q ks' ∧ Bao1xKrakenRel s' env' g' ks' := by
  have hWbV1 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).wb.valid = 1#1 := by
    have hCommit' : (PipeArb.wbCommitEval.eval
      ((cpuStages s.1).2.2.1.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1,
       (cpuStages s.1).2.2.2.1.2.1, (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.2.2.2.1,
       (cpuStages s.1).2.2.1.2.2.2.1.1,
       (DataCache.dcacheWbCombMod.eval
         (cpuDCache s.1,
          ((cpuStages s.1).2.2.1.1 &&& (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1) |||
            (cpuStages s.1).2.2.2.1.2.1,
          (cpuStages s.1).2.2.1.2.2.2.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.1, ())).1.2.2.2.2.2.2.2.2.2.2.1,
       (DataCache.dcacheWbCombMod.eval
         (cpuDCache s.1,
          ((cpuStages s.1).2.2.1.1 &&& (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1) |||
            (cpuStages s.1).2.2.2.1.2.1,
          (cpuStages s.1).2.2.1.2.2.2.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.1, ())).1.2.2.2.1,
       (DataCache.dcacheWbCombMod.eval
         (cpuDCache s.1,
          ((cpuStages s.1).2.2.1.1 &&& (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1) |||
            (cpuStages s.1).2.2.2.1.2.1,
          (cpuStages s.1).2.2.1.2.2.2.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.1, ())).1.2.2.2.2.2.2.2.2.1,
       (DataCache.dcacheWbCombMod.eval
         (cpuDCache s.1,
          ((cpuStages s.1).2.2.1.1 &&& (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1) |||
            (cpuStages s.1).2.2.2.1.2.1,
          (cpuStages s.1).2.2.1.2.2.2.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.1, ())).1.2.2.2.2.2.2.1,
       (DataCache.dcacheWbCombMod.eval
         (cpuDCache s.1,
          ((cpuStages s.1).2.2.1.1 &&& (cpuStages s.1).2.2.1.2.2.2.1.2.2.2.1) |||
            (cpuStages s.1).2.2.2.1.2.1,
          (cpuStages s.1).2.2.1.2.2.2.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.2.1,
          (DbusAxi.dbusAxiFullOut.eval (cpuDbusAxi s.1)).2.1.2.1, ())).1.2.2.2.2.2.2.2.1,
       ())).1 = 1#1 := hCommit
    exact ((wbCommit_eval_props _).1 hCommit').1
  have hWbSome : g.wbG.isSome = true := hInv.wbPresence.mpr hWbV1
  cases hWbG : g.wbG with
  | none => rw [hWbG] at hWbSome; cases hWbSome
  | some w =>
    have hWs := hInv.stageSpec.wbSpec w hWbG
    have hAbsPc : absPc s.1 = w.pc := by
      rw [hInv.absPcEq, ghostOldestPc, hWbG]
    obtain ⟨hExec, hReg', hMem', hPc'⟩ :=
      wb_commit_updates_arch_of_pipeGhostInv img baseAddr s s' env env' inp g w
        hInv hStep hNoRst hDbgIdle hWbG hCommit hDecNoExc hHadExc' hExcValids'
    obtain ⟨ks', hQ', hRegs', hMemEq', hPcEq'⟩ :=
      instExec_refines_kraken_byteStep1 img baseAddr w.pc w.inst env.codeMem
        g.archReg0 g.archMem0 w.rd w.wbData w.nextPc (w.applyMem g.archMem0) ks Q
        hInv.codeMemHasImg hM2 hWs.fetchedCode (hAbsPc ▸ hRange)
        (pc_mod4_of_extract02 hWs.pcAligned) hExec hRel.regsEq hRel.memEq
        (hAbsPc ▸ hRel.pcEq) hKrStep
    have hArchReg' : g'.archReg0 = regFileWrite g.archReg0 w.rd w.wbData :=
      hInv'.archReg0Eq.trans hReg'
    have hArchMem' : g'.archMem0 = w.applyMem g.archMem0 :=
      hInv'.archMem0Eq.trans hMem'
    refine ⟨ks', hQ', ?_⟩
    exact
      { regsEq := hArchReg' ▸ hRegs'
        memEq  := hArchMem' ▸ hMemEq'
        pcEq   := hPc' ▸ hPcEq'
        x0Zero := regsAgree32_x0 (hArchReg' ▸ hRegs') }

/-- **Live `CoreBusStep` WriteBack Stutter Preservation
(`coreBusStep_stutter_preserves_kraken_rel`):**
Whenever `PipeGhostInv` holds before and after a live `CoreBusStep` with no WriteBack retirement
(`(coreWbCommit s.1).fire = 0#1`), `Bao1xKrakenRel` holds for the exact same Kraken state `ks`. -/
theorem coreBusStep_stutter_preserves_kraken_rel
    (img : ByteArray) (baseAddr : BitVec 32)
    (s s' : CoreBridge.CoreWithRams) (env env' : Bao1xBusEnvState)
    (inp : Core.CpuAclkIn.interp) (g g' : PipeGhost)
    (ks : Kraken.RISCV.MachineState 32)
    (hInv : PipeGhostInv img baseAddr s env g)
    (hInv' : PipeGhostInv img baseAddr s' env' g')
    (hStep : CoreBusStep s env inp s' env')
    (hNoRst : qget(inp.rst) = 0#1)
    (hDbgIdle : DebugMooreQuiescent qget(inp.dbgMoore))
    (hStutter : qget((coreWbCommit s.1) .fire) = 0#1)
    (hDecNoExc : (Fetch.FetchStateRec.ofQ (cpuFetch s.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache s.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache s.1)) .fetchData))
    (hHadExc' : qget((cpuCsrTrap s'.1) .micro.excPipe.hadException) = 0#1)
    (hExcValids' : qget((cpuCsrTrap s'.1) .micro.excPipe.excValids) = 0#4)
    (hRel : Bao1xKrakenRel s env g ks) :
    Bao1xKrakenRel s' env' g' ks := by
  obtain ⟨hReg', hMem', hPc'⟩ :=
    wb_stutter_preserves_arch_of_pipeGhostInv img baseAddr s s' env env' inp g
      hInv hStep hNoRst hDbgIdle hStutter hDecNoExc hHadExc' hExcValids'
  have hArchReg' : g'.archReg0 = g.archReg0 := hInv'.archReg0Eq.trans hReg'
  have hArchMem' : g'.archMem0 = g.archMem0 := hInv'.archMem0Eq.trans hMem'
  exact
    { regsEq := hArchReg' ▸ hRel.regsEq
      memEq  := hArchMem' ▸ hRel.memEq
      pcEq   := hPc' ▸ hRel.pcEq
      x0Zero := hArchReg' ▸ hRel.x0Zero }

/-! ## 5. Multi-Step `Eventually` Elimination (`coreTrace_sound_of_kraken_eventually_at_ra`) -/

private theorem pcInImage_of_eventually_ne {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64} {P : MachineState cfg.bits → Prop}
    {ks : MachineState cfg.bits}
    (hev : Eventually (byteStep1 cfg img baseAddr) (fun st => st.pc = ra ∧ P st) ks)
    (hne : ks.pc ≠ ra) :
    pcInImage baseAddr img.size ks.pc := by
  induction hev with
  | done s hp => exact absurd hp.1 hne
  | step s mid_p hs _ ih =>
    by_cases hin : pcInImage baseAddr img.size s.pc
    · exact hin
    · exfalso
      have hstut : mid_p s := by
        unfold byteStep1 stepB at hs
        simp only [hin, ↓reduceIte] at hs
        exact hs
      exact hin (ih s hstut hne)

private theorem step_of_eventually_ne {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64} {P : MachineState cfg.bits → Prop}
    {ks : MachineState cfg.bits}
    (hev : Eventually (byteStep1 cfg img baseAddr) (fun st => st.pc = ra ∧ P st) ks)
    (hne : ks.pc ≠ ra) :
    ∃ mid_p, byteStep1 cfg img baseAddr ks mid_p ∧
      ∀ m, mid_p m →
        Eventually (byteStep1 cfg img baseAddr) (fun st => st.pc = ra ∧ P st) m := by
  cases hev with
  | done _ hp => exact absurd hp.1 hne
  | step _ mid_p hs hcont => exact ⟨mid_p, hs, hcont⟩

/-- **Multi-Step `Eventually` Elimination (`coreTrace_sound_of_kraken_eventually_at_ra`):**
Given any live `CoreBusStep` trace `tr` with `PipeGhostInv` at every cycle `k ≤ t`, no commits
at return address `ra` (`RaOutside32 baseAddr img.size ra`) prior to `t`, and a Kraken
`Eventually (byteStep1 .rv32im img baseAddr) (fun st => st.pc = ra64 ∧ P st) ks0` proof:
at cycle `t` where `absPc (tr t).1.1 = ra`, there exists `ks_f` satisfying `P ks_f` and
`Bao1xKrakenRel (tr t).1 (tr t).2.1 (tr t).2.2 ks_f`. -/
theorem coreTrace_sound_of_kraken_eventually_at_ra
    (img : ByteArray) (baseAddr ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (tr : Nat → CoreBridge.CoreWithRams × Bao1xBusEnvState × PipeGhost)
    (inps : Nat → Core.CpuAclkIn.interp)
    (ks0 : Kraken.RISCV.MachineState 32)
    (t : Nat)
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hInvAll : ∀ k ≤ t, PipeGhostInv img baseAddr (tr k).1 (tr k).2.1 (tr k).2.2)
    (hStepAll : ∀ k < t, CoreBusStep (tr k).1 (tr k).2.1 (inps k) (tr (k + 1)).1 (tr (k + 1)).2.1)
    (hNoRstAll : ∀ k < t, qget((inps k) .rst) = 0#1)
    (hDbgAll : ∀ k < t, DebugMooreQuiescent qget((inps k) .dbgMoore))
    (hDecAll : ∀ k < t,
      (Fetch.FetchStateRec.ofQ (cpuFetch (tr k).1.1)).s2Valid = 1#1 →
      qget((icDecode (cpuICache (tr k).1.1)) .hitValid) = 1#1 →
      IsBareMModeRv32imInst qget((icDecode (cpuICache (tr k).1.1)) .fetchData))
    (hNoCommitAtRa : ∀ k < t, qget((coreWbCommit (tr k).1.1) .fire) = 1#1 →
      absPc (tr k).1.1 ≠ ra)
    (hRel0 : Bao1xKrakenRel (tr 0).1 (tr 0).2.1 (tr 0).2.2 ks0)
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hat : absPc (tr t).1.1 = ra) :
    ∃ ks_f, P ks_f ∧ Bao1xKrakenRel (tr t).1 (tr t).2.1 (tr t).2.2 ks_f := by
  let ra64 : Int64 := Int64.ofBitVec (ra.zeroExtend 64)
  have hReach : ∀ k ≤ t, ∃ ks,
      Eventually (byteStep1 .rv32im img baseAddr)
        (fun st => st.pc = ra64 ∧ P st) ks ∧
      Bao1xKrakenRel (tr k).1 (tr k).2.1 (tr k).2.2 ks := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨ks0, hev, hRel0⟩
    | succ k ih =>
      intro hle
      have hlt : k < t := Nat.lt_of_succ_le hle
      obtain ⟨ks, hevK, hRelK⟩ := ih (Nat.le_of_lt hlt)
      have hInvK := hInvAll k (Nat.le_of_lt hlt)
      have hInvK' := hInvAll (k + 1) hle
      have hHad' : qget((cpuCsrTrap (tr (k + 1)).1.1) .micro.excPipe.hadException) = 0#1 :=
        hInvK'.bareMMode.hadExcZero
      have hExc' : qget((cpuCsrTrap (tr (k + 1)).1.1) .micro.excPipe.excValids) = 0#4 :=
        hInvK'.bareMMode.excValidsZero
      rcases bv1_cases qget((coreWbCommit (tr k).1.1) .fire) with hFire0 | hFire1
      · exact ⟨ks, hevK, coreBusStep_stutter_preserves_kraken_rel img baseAddr
          (tr k).1 (tr (k + 1)).1 (tr k).2.1 (tr (k + 1)).2.1 (inps k)
          (tr k).2.2 (tr (k + 1)).2.2 ks
          hInvK hInvK' (hStepAll k hlt) (hNoRstAll k hlt) (hDbgAll k hlt) hFire0
          (hDecAll k hlt) hHad' hExc' hRelK⟩
      · have hPcNe : absPc (tr k).1.1 ≠ ra := hNoCommitAtRa k hlt hFire1
        have hKsNe : ks.pc ≠ ra64 := by
          intro hEq
          apply hPcNe
          have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) (hRelK.pcEq.symm.trans hEq)
          simpa [ra64, int64_ofBitVec_zeroExtend_setWidth] using h32
        have hInK : pcInImage baseAddr img.size ks.pc := pcInImage_of_eventually_ne hevK hKsNe
        have hRangeK : AddrInRange baseAddr img.size (absPc (tr k).1.1) :=
          addrInRange_of_pcInImage (hRelK.pcEq ▸ hInK)
        obtain ⟨mid_p, hStepK, hContK⟩ := step_of_eventually_ne hevK hKsNe
        obtain ⟨ks', hMid', hRelK'⟩ := coreBusStep_commit_refines_kraken_byteStep1 img baseAddr
          (tr k).1 (tr (k + 1)).1 (tr k).2.1 (tr (k + 1)).2.1 (inps k)
          (tr k).2.2 (tr (k + 1)).2.2 ks mid_p
          hM2 hInvK hInvK' (hStepAll k hlt) (hNoRstAll k hlt) (hDbgAll k hlt) hFire1
          (hDecAll k hlt) hHad' hExc' hRangeK hRelK hStepK
        exact ⟨ks', hContK ks' hMid', hRelK'⟩
  obtain ⟨ks_f, hevT, hRelT⟩ := hReach t (Nat.le_refl t)
  have hPcF : ks_f.pc = ra64 := by rw [hRelT.pcEq, hat]
  have hOut : ¬ pcInImage baseAddr img.size ra64 := not_pcInImage_of_raOutside32 hRaOut
  exact ⟨ks_f, byte_eventually_sound_at_ra hOut hevT (.refl (cfg := .rv32im) ks_f) hPcF, hRelT⟩

/-! ## 6. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.instExec_refines_kraken_byteStep1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms instExec_refines_kraken_byteStep1

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.coreBusStep_commit_refines_kraken_byteStep1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coreBusStep_commit_refines_kraken_byteStep1

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.coreBusStep_stutter_preserves_kraken_rel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coreBusStep_stutter_preserves_kraken_rel

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.coreTrace_sound_of_kraken_eventually_at_ra'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coreTrace_sound_of_kraken_eventually_at_ra

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
