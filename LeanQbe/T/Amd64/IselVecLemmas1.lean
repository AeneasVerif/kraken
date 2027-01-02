module

public import LeanQbe.T.Amd64.IselVec
public import LeanQbe.T.Amd64.FrameLemmas
public import LeanQbe.T.Amd64.IselStepRules
public import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.PeelTactics
import LeanQbe.T.IselVecBytesKit

/-!
# SysV x64 Vector Target Verification — Part 1

Bank invariants, Kraken `RegZmms`/`AvxOperation` step helpers, `BitVec.ofLanes` bit extraction,
64-byte slot/region bridges, `x64VecSpec` non-op obligations (`vmov`, `vmovi`, `vslotSt`, `vslotLd`,
`vload`, `vstore`), and corresponding `NoLab` theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std Std.ExtHashMap Kraken.X64
open scoped LeanQbe.T.Amd64.IselStep LeanQbe.T.BvHom

@[simp] public theorem x64AvxRegOf_base (w : SlotWidth) (r : RegMm) :
    (x64AvxRegOf w r).base = r := by
  cases w <;> rfl

@[simp] public theorem RegZmms.get512_set_avx_same (s : RegZmms) (w : SlotWidth) (r : RegMm)
    (v : (x64AwOf w).type) :
    (s.set (x64AvxRegOf w r) v).get512 r = v.setWidth 512 := by
  have h := RegZmms.get512_set_same s (x64AvxRegOf w r) v
  cases w <;> exact h

public theorem RegZmms.get512_set_avx_of_ne (s : RegZmms) (w : SlotWidth) {r r' : RegMm}
    (h : r ≠ r') (v : (x64AwOf w).type) : (s.set (x64AvxRegOf w r) v).get512 r' = s.get512 r' := by
  apply RegZmms.get512_set_of_ne
  cases w <;> exact h

namespace IselStep

@[scoped isel_step]
public theorem fallsTo_vmovdqu32_reg (w : SlotWidth) (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo
      (x64Avx w (.vmovdqu32 (.avx (x64AvxRegOf w vd)) (.avx (x64AvxRegOf w vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        ((s.zmms.get512 vs).setWidth (x64AwOf w).bits)) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, RegZmms.get_eq_setWidth, x64AvxRegOf_base]
  exact hk _ rfl

@[scoped isel_step]
public theorem fallsTo_movups_reg (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.movups (.avx (.xmm vd)) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        ((s.zmms.get512 vs).setWidth 128)) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg, RegZmms.get_eq_setWidth, AvxReg.base]
  exact hk _ rfl

@[scoped isel_step]
public theorem fallsTo_vmovIn64_reg (vd : RegMm) (rs : Reg64) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovIn .W64 (.xmm vd) (.reg (q rs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        ((s.regs.get64 rs).setWidth 128)) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, MachineData.setAvxReg, BitVec.zeroExtend_eq_setWidth]
  exact hk _ rfl

@[scoped isel_step]
public theorem fallsTo_vmovq_reg (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovq (.xmm vd) (.xmm vs))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 vs).setWidth 64).setWidth 128)) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, MachineData.setAvxReg, RegZmms.get_eq_setWidth,
    AvxReg.base, take_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

@[scoped isel_step]
public theorem fallsTo_pshufd_reg (vd vs : RegMm) (c : Int64) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.pshufd (.avx (.xmm vd)) (.avx (.xmm vs)) (.int64 c))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        (((s.zmms.get512 vs).setWidth 128).shuffleDwords (c.toBitVec.setWidth 8))) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg, RegZmms.get_eq_setWidth, AvxReg.base, ConstExpr.interp!,
    take_eq_setWidth]
  exact hk _ rfl

@[scoped isel_step]
public theorem fallsTo_vpternlogd_reg (w : SlotWidth) (vd s2 s3 : RegMm) (c : Int64)
    (s : MachineData) :
    Directive.FallsTo
      (x64Avx w (.vpternlog .W32 (.avx (x64AvxRegOf w vd)) (.avx (x64AvxRegOf w s2))
        (.avx (x64AvxRegOf w s3)) (.int64 c))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        (BitVec.ternaryLogic
          ((s.zmms.get512 vd).setWidth (x64AwOf w).bits)
          ((s.zmms.get512 s2).setWidth (x64AwOf w).bits)
          ((s.zmms.get512 s3).setWidth (x64AwOf w).bits) (c.toBitVec.setWidth 8))) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, RegZmms.get_eq_setWidth, x64AvxRegOf_base, ConstExpr.interp!,
    take_eq_setWidth]
  exact hk _ rfl

@[scoped isel_step]
public theorem fallsTo_vpternlogd_128 (vd s2 s3 : RegMm) (c : Int64) (s : MachineData) :
    Directive.FallsTo
      (x64Avx128 (.vpternlog .W32 (.avx (.xmm vd)) (.avx (.xmm s2)) (.avx (.xmm s3)) (.int64 c))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (BitVec.ternaryLogic
          ((s.zmms.get512 vd).setWidth 128)
          ((s.zmms.get512 s2).setWidth 128)
          ((s.zmms.get512 s3).setWidth 128) (c.toBitVec.setWidth 8))) }) :=
  fallsTo_vpternlogd_reg .w128 vd s2 s3 c s

@[scoped isel_step]
public theorem fallsTo_vmovOut64_reg (rd : Reg64) (vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovOut .W64 (.reg (q rd)) (.xmm vs))) s
      (fun s' => s' = { s with regs := s.regs.set64 rd ((s.zmms.get512 vs).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, RegZmms.get_eq_setWidth, AvxReg.base,
    take_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

@[scoped isel_step]
public theorem fallsTo_x64TernlogD (w : SlotWidth) (vd s2 s3 : RegMm) (imm : BitVec 8)
    (s : MachineData) :
    Directive.FallsTo (x64TernlogD w vd s2 s3 imm) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        (BitVec.ternaryLogic
          ((s.zmms.get512 vd).setWidth (x64AwOf w).bits)
          ((s.zmms.get512 s2).setWidth (x64AwOf w).bits)
          ((s.zmms.get512 s3).setWidth (x64AwOf w).bits) imm)) }) := by
  intro _ _ _ _ _ hk
  have himm : (Int64.ofNat imm.toNat).toBitVec.take 8 = imm := imm8_take imm
  dsimp only [x64TernlogD, x64TernlogI, Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, RegZmms.get_eq_setWidth, x64AvxRegOf_base,
    ConstExpr.interp!, himm]
  exact hk _ rfl

end IselStep

/-! ## 1. Bank invariants & slot-width classification -/

public theorem x64Vec_disj : ∀ r ∈ x64VecScratch,
    r ∉ x64VecAllocatable ∧ r ∉ x64VecArgRegs ∧ r ∉ x64VecRetRegs := by
  intro r hr
  simp only [x64VecScratch, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    simp [x64VecAllocatable, x64VecArgRegs, x64VecRetRegs]

public theorem x64VecArgRegs_nodup : x64VecArgRegs.Nodup := by decide
public theorem x64VecRetRegs_nodup : x64VecRetRegs.Nodup := by decide

public theorem x64AbiVec_slot : ∀ t, x64IsAbiVec t = true → (x64VecSlotWidth t).isSome = true := by
  intro t ht
  dsimp only [x64IsAbiVec] at ht
  rcases Bool.or_eq_true_iff.mp ht with hfd | hvec
  · obtain rfl : t = .float .d := beq_iff_eq.mp hfd
    decide
  · obtain ⟨hvb, h128⟩ := Bool.and_eq_true_iff.mp hvec
    have h128' : t.size = 128 := beq_iff_eq.mp h128
    cases t with
    | float f => cases f <;>
        simp [x64IsVecBits, x64IsI32Vec, x64IsF32Vec, Ty.size, Fmt.width] at hvb h128'
    | _ =>
      dsimp only [x64VecSlotWidth]
      rw [hvb]; simp only [h128']; split <;> rfl

public theorem ne_of_not_mem_x64VecScratch {r : RegMm} (hr : r ∉ x64VecScratch) :
    r ≠ .mm14 ∧ r ≠ .mm15 := by
  simp only [x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact hr

private theorem x64IsI32Vec_bits {n : Nat} : x64IsI32Vec (.bits n) = (n == 32) := by
  by_cases hn : n = 32
  · subst hn; decide
  · rw [beq_eq_false_iff_ne.mpr hn]
    delta x64IsI32Vec x64IsI32Vec.match_1 x64IsI32Vec._sparseCasesOn_1 x64IsI32Vec._f
    dsimp only; rw [dite_eq_right (fun h => absurd h hn)]

public theorem x64VecSlotWidth_pair_or_f64 {t : Ty} {w : SlotWidth}
    (hw : x64VecSlotWidth t = some w) :
    t = .float .d ∨ ∃ a b, t = .pair a b := by
  cases t with
  | pair a b => exact Or.inr ⟨a, b, rfl⟩
  | bool => dsimp only [x64VecSlotWidth, x64IsVecBits, x64IsI32Vec, x64IsF32Vec] at hw; cases hw
  | bits n =>
    by_cases hn : n = 32
    · subst hn
      dsimp only [x64VecSlotWidth, x64IsVecBits, x64IsI32Vec, x64IsF32Vec, Ty.size] at hw
      cases hw
    · dsimp only [x64VecSlotWidth, x64IsF64Vec, x64IsVecBits, x64IsF32Vec] at hw
      simp only [x64IsI32Vec_bits] at hw; simp [hn] at hw
  | float f =>
    cases f with
    | d => exact Or.inl rfl
    | h | s | q =>
      dsimp only [x64VecSlotWidth, x64IsF64Vec, x64IsVecBits, x64IsI32Vec, x64IsF32Vec, Ty.size,
        Fmt.width] at hw
      cases hw

public theorem x64VecSlotWidth_bits_eq {t : Ty} {w : SlotWidth} (hw : x64VecSlotWidth t = some w) :
    w.bits = t.size := by
  rcases x64VecSlotWidth_pair_or_f64 hw with rfl | ⟨a, b, rfl⟩
  · dsimp only [x64VecSlotWidth] at hw; cases hw; rfl
  · dsimp only [x64VecSlotWidth] at hw
    cases hf : x64IsF64Vec (.pair a b)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hw
      cases hb : x64IsVecBits (.pair a b)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hw; cases hw
      · simp only [hb, ↓reduceIte] at hw
        split at hw <;> first | (cases hw; symm; assumption) | cases hw
    · simp only [hf, ↓reduceIte] at hw
      split at hw <;> first | (cases hw; symm; assumption) | cases hw

public theorem x64VecSlotWidth_le_awBits {t : Ty} {w : SlotWidth}
    (hw : x64VecSlotWidth t = some w) :
    t.size ≤ (x64AwOf w).bits := by
  rw [← x64VecSlotWidth_bits_eq hw]
  cases w <;> decide

public theorem x64VecSlotWidth_le_512 {t : Ty} {w : SlotWidth} (hw : x64VecSlotWidth t = some w) :
    t.size ≤ 512 :=
  x64VecSlotWidth_bits_eq hw ▸ w.bits_le_512

public theorem x64IsI32Vec_size_bytes {t : Ty} (h : x64IsI32Vec t = true) : 8 * t.bytes = t.size :=
  vecPred_size_bytes x64IsI32Vec (fun u hu hnp => by
    cases u with
    | bool | float _ => dsimp only [x64IsI32Vec] at hu; cases hu
    | pair a b => exact absurd rfl (hnp a b)
    | bits n =>
      by_cases hn : n = 32
      · subst hn; rfl
      · rw [x64IsI32Vec_bits] at hu; simp [hn] at hu)
    (fun a b hab => by
      dsimp only [x64IsI32Vec] at hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      exact hab)
    t h

public theorem x64IsF32Vec_size_bytes {t : Ty} (h : x64IsF32Vec t = true) : 8 * t.bytes = t.size :=
  vecPred_size_bytes x64IsF32Vec (fun u hu hnp => by
    cases u with
    | bool | bits _ => dsimp only [x64IsF32Vec] at hu; cases hu
    | pair a b => exact absurd rfl (hnp a b)
    | float f => cases f <;> first | rfl | (dsimp only [x64IsF32Vec] at hu; cases hu))
    (fun a b hab => by
      dsimp only [x64IsF32Vec] at hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      exact hab)
    t h

public theorem x64IsF64Vec_size_bytes {t : Ty} (h : x64IsF64Vec t = true) : 8 * t.bytes = t.size :=
  vecPred_size_bytes x64IsF64Vec (fun u hu hnp => by
    cases u with
    | bool | bits _ => dsimp only [x64IsF64Vec] at hu; cases hu
    | pair a b => exact absurd rfl (hnp a b)
    | float f => cases f <;> first | rfl | (dsimp only [x64IsF64Vec] at hu; cases hu))
    (fun a b hab => by
      dsimp only [x64IsF64Vec] at hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      exact hab)
    t h

public theorem x64IsVecBits_of_slot_ne_w64 {t : Ty} {w : SlotWidth}
    (hw : x64VecSlotWidth t = some w) (hne : w ≠ .w64) (hnf : x64IsF64Vec t = false) :
    x64IsVecBits t = true := by
  rcases x64VecSlotWidth_pair_or_f64 hw with rfl | ⟨a, b, rfl⟩
  · dsimp only [x64VecSlotWidth] at hw; cases hw; exact absurd rfl hne
  · by_cases h : x64IsVecBits (.pair a b) = true
    · exact h
    · dsimp only [x64VecSlotWidth] at hw; simp [hnf, h] at hw

public theorem x64VecSlotWidth_size_bytes {t : Ty} {w : SlotWidth}
    (hw : x64VecSlotWidth t = some w) : 8 * t.bytes = t.size := by
  rcases x64VecSlotWidth_pair_or_f64 hw with rfl | ⟨a, b, rfl⟩
  · rfl
  · by_cases hf : x64IsF64Vec (.pair a b) = true
    · exact x64IsF64Vec_size_bytes hf
    · have hvb : x64IsVecBits (.pair a b) = true := by
        by_cases h : x64IsVecBits (.pair a b) = true
        · exact h
        · dsimp only [x64VecSlotWidth] at hw; simp [hf, h] at hw
      rcases Bool.or_eq_true_iff.mp hvb with h | h
      · exact x64IsI32Vec_size_bytes h
      · exact x64IsF32Vec_size_bytes h

public theorem x64VecSlotWidth_bytes {t : Ty} {w : SlotWidth} (hw : x64VecSlotWidth t = some w) :
    t.bytes = 8 * w.slots := by
  have hbs := x64VecSlotWidth_size_bytes hw
  have hbits := x64VecSlotWidth_bits_eq hw
  rw [SlotWidth.bits_eq_64_mul_slots] at hbits
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
    (hbs.trans (hbits.symm.trans (by rw [← Nat.mul_assoc])))

public theorem x64AwOf_bytes_of_ne_w64 {w : SlotWidth} (hne : w ≠ .w64) :
    (x64AwOf w).bytes = 8 * w.slots := by
  cases w <;> first | exact absurd rfl hne | rfl

public theorem x64AwOf_bits_of_ne_w64 {w : SlotWidth} (hne : w ≠ .w64) :
    (x64AwOf w).bits = w.bits := by
  cases w <;> first | exact absurd rfl hne | rfl

public theorem x64AwOf_bits_le (w : SlotWidth) : (x64AwOf w).bits ≤ 512 := by
  cases w <;> decide

public theorem x64W_bits_le_awBits (w : SlotWidth) : w.bits ≤ (x64AwOf w).bits := by
  cases w <;> decide

/-! ## 2. BitVec, `ofLanes`, `RegZmms`, and `Effects.All` helpers -/

public theorem setWidth_512_cast {w : SlotWidth} {t : Ty} (ht : t.size = w.bits)
    (x : BitVec t.size) :
    ((x.setWidth 512).setWidth w.bits) = x.cast ht := by
  rw [BitVec.setWidth_setWidth_of_le _ w.bits_le_512]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, hi, decide_true, Bool.true_and]

private theorem tuple_get_ofFn {α : Type} :
    ∀ {n : Nat} (f : Fin n → α) (i : Fin n), (Tuple.ofFn f).get i = f i
  | 0, _, i => i.elim0
  | 1, _, ⟨0, _⟩ => rfl
  | _ + 2, _, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ =>
    tuple_get_ofFn (n := n + 1) (fun j => f j.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

public theorem lanes_get_ofFn (laneW : LaneWidth) (simdW : AvxWidth)
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits)
    (h : laneW.bits < simdW.bits) (i : Fin (simdW.bits / laneW.bits)) :
    (Lanes.ofFn laneW simdW f h).get i = f i := by
  cases laneW <;> cases simdW <;>
    first | exact absurd h (by decide) | exact tuple_get_ofFn f i

private theorem getLsbD_flattenList {c : Nat} (hpos : 0 < c) :
    ∀ (ls : List (BitVec c)) (i : Nat) (hi : i < c * ls.length),
      (BitVec.flattenList ls).getLsbD i =
        (ls.reverse[i / c]'(by
          rw [List.length_reverse]
          exact (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_comm c ls.length ▸ hi))).getLsbD (i % c)
  | [], i, hi => by simp at hi
  | x :: xs, i, hi => by
    have hmul : c * (x :: xs).length = c * xs.length + c := by simp [Nat.mul_succ]
    have hfl : BitVec.flattenList (x :: xs) =
        (x ++ BitVec.flattenList xs).cast (by simp [Nat.mul_succ, Nat.add_comm]) := by
      simp [BitVec.flattenList]
    rw [hfl, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : i < c * xs.length
    · have hd : i / c < xs.length :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_comm c xs.length ▸ hlt)
      simp only [hlt, ↓reduceIte, List.reverse_cons]
      rw [getLsbD_flattenList hpos xs i hlt, List.getElem_append_left (by simp [hd])]
    · have hge := Nat.le_of_not_lt hlt
      have hd : i / c = xs.length := by
        have h1 : i / c < xs.length + 1 :=
          (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; simpa [Nat.mul_succ] using hi)
        have h2 : xs.length ≤ i / c := by
          have := Nat.div_le_div_right (c := c) hge
          rwa [Nat.mul_comm c xs.length, Nat.mul_div_cancel _ hpos] at this
        omega
      have hsub : i - c * xs.length = i % c := by
        have hdm := Nat.div_add_mod i c; rw [hd] at hdm
        conv => lhs; rw [← hdm]
        exact Nat.add_sub_cancel_left _ _
      simp only [hlt, ↓reduceIte, List.reverse_cons, hsub]
      rw [List.getElem_append_right (by simp [hd])]
      simp [hd]

public theorem getLsbD_ofLanes {simdW : AvxWidth} {laneW : LaneWidth}
    (f : Fin (simdW.bits / laneW.bits) → BitVec laneW.bits)
    (h : laneW.bits ≤ simdW.bits) (i : Nat) (hi : i < simdW.bits) :
    (BitVec.ofLanes simdW laneW f h).getLsbD i =
      (f ⟨i / laneW.bits, by
        have hpos : 0 < laneW.bits := by cases laneW <;> decide
        have hmul := LaneWidth.bits_mul_div laneW simdW h
        exact (Nat.div_lt_iff_lt_mul hpos).mpr
          (Nat.mul_comm laneW.bits _ ▸ hmul.symm ▸ hi)⟩).getLsbD
        (i % laneW.bits) := by
  have hpos : 0 < laneW.bits := by cases laneW <;> decide
  have hmul := LaneWidth.bits_mul_div laneW simdW h
  have hi' : i < laneW.bits * ((List.finRange (simdW.bits / laneW.bits)).map f).reverse.length := by
    simpa [hmul] using hi
  rw [BitVec.ofLanes, BitVec.getLsbD_cast, getLsbD_flattenList hpos _ i hi']
  simp

public theorem getLsbD_mapLanes {simdW : AvxWidth} (laneW : LaneWidth)
    (f : BitVec laneW.bits → BitVec laneW.bits) (a : BitVec simdW.bits)
    (h : laneW.bits < simdW.bits) (i : Nat) (hi : i < simdW.bits) :
    (BitVec.mapLanes laneW f a h).getLsbD i =
      (f (a.lane laneW.bits (i / laneW.bits))).getLsbD (i % laneW.bits) := by
  unfold BitVec.mapLanes Lanes.toBitVec Lanes.map BitVec.toLanes
  rw [getLsbD_ofLanes _ (Nat.le_of_lt h) i hi, lanes_get_ofFn, lanes_get_ofFn]
  rfl

public theorem getLsbD_packedBinOp {simdW : AvxWidth} (laneW : LaneWidth)
    (op : BitVec laneW.bits → BitVec laneW.bits → BitVec laneW.bits)
    (a b : BitVec simdW.bits) (h : laneW.bits < simdW.bits) (i : Nat) (hi : i < simdW.bits) :
    (BitVec.packedBinOp laneW op a b h).getLsbD i =
      (op (a.lane laneW.bits (i / laneW.bits))
          (b.lane laneW.bits (i / laneW.bits))).getLsbD (i % laneW.bits) := by
  unfold BitVec.packedBinOp Lanes.toBitVec Lanes.zipWith BitVec.toLanes
  rw [getLsbD_ofLanes _ (Nat.le_of_lt h) i hi, lanes_get_ofFn, lanes_get_ofFn, lanes_get_ofFn]
  rfl

public theorem vecFallsTo_of_wp {h : Host} {k : Nat} {c : List Directive}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask} {s : MachineData}
    {Q : MachineData → Prop} {post : MachineState → Prop}
    (hwp : @Program.wp h c
      (fun s' => Q s' ∧ x64Mach.Frame x64CondReads s s' gClob vClob fClob)
      (fun _ _ => False) s) :
    x64Mach.FallsTo x64CondReads h k c gClob vClob fClob s Q post := by
  letI := h
  intro hc hk
  exact Program.wp.eventually hwp hc
    (fun s' ⟨hq, hfr⟩ => hk s' hq hfr) (fun _ _ hf => False.elim hf)

public theorem vecFrame_upd {s s' : MachineData} {gClob : List Reg64} {vClob : List RegMm}
    {fClob : FlagMask}
    (hg : ∀ r, r ∉ gClob → s'.regs.get64 r = s.regs.get64 r)
    (hv : ∀ vr, vr ∉ vClob → s'.zmms.get512 vr = s.zmms.get512 vr)
    (hf : fClob = maskAll ∨ s'.status = s.status) :
    x64Mach.Frame x64CondReads s s' gClob vClob fClob :=
  ⟨hg, hv, hf.elim (fun e => e ▸ updFlags_maskAll s s') (fun h => updFlags_of_status_eq h _)⟩

@[t_step_simp]
public theorem x64AtBaseR10_interp [Kraken.Labels] (regs : Reg64s) (rb : Reg64) (p :
  Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ (x64AtBaseR10 rb) regs p).zeroExtend 64 =
      regs.get64 rb + regs.get64 .r10 := by
  simp only [AddrExpr.interp, BitVec.toAddressSize, BitVec.take, Width.bytes,
    ConstExpr.interp!, Int64.toInt_zero, Int.add_zero, BitVec.signed, BitVec.extractLsb'_eq_self,
    BitVec.zeroExtend, BitVec.setWidth_eq]
  rw [show (↑(1 : Nat) : Int) = 1 from rfl, Int.mul_one]
  exact ofInt_toInt_add (regs.get64 rb) (regs.get64 .r10)

public theorem load_All_of_loadInt (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) (i : Int)
    (hload : Mem.loadInt s.dmem addr w.bytes = some i) :
    (MachineData.load s addr w ret).All post ↔ (ret (.ofInt w.bits i) s).All post := by
  unfold Mem.loadInt at hload
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at hload; cases hload
  | some bs =>
    rw [hb, Option.map_some, Option.some.injEq] at hload; subst hload
    simp [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes,
      Kraken.Effects.All_require_read_access, hb]

public theorem store_All_of_loadInt (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type)
    (ret : MachineData → Effects) (post : MachineState → Prop) (i : Int)
    (hload : Mem.loadInt s.dmem addr w.bytes = some i) :
    (MachineData.store s addr v ret).All post ↔
      (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  unfold Mem.loadInt at hload
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at hload; cases hload
  | some bs =>
    simp [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes,
      Kraken.Effects.All_require_write_access, Int.toBytes_length, hb, Mem.storeInt]

public theorem loadAvx_All_of_loadInt (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) (i : Int)
    (hload : Mem.loadInt s.dmem addr w.bytes = some i) :
    (MachineData.loadAvx s addr w ret false).All post ↔ (ret (.ofInt w.bits i) s).All post := by
  unfold Mem.loadInt at hload
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at hload; cases hload
  | some bs =>
    rw [hb, Option.map_some, Option.some.injEq] at hload; subst hload
    simp [MachineData.loadAvx, MachineData.loadBytes, Kraken.Effects.loadBytes,
      Kraken.Effects.All_require_read_access, hb]

public theorem storeAvx_All_of_loadInt (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (v : w.type)
    (ret : MachineData → Effects) (post : MachineState → Prop) (i : Int)
    (hload : Mem.loadInt s.dmem addr w.bytes = some i) :
    (MachineData.storeAvx s addr v ret false).All post ↔
      (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  unfold Mem.loadInt at hload
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at hload; cases hload
  | some bs =>
    simp [MachineData.storeAvx, MachineData.storeBytes, Kraken.Effects.storeBytes,
      Kraken.Effects.All_require_write_access, Int.toBytes_length, hb, Mem.storeInt]

/-! ## 3. Single-instruction and addressing `Directive.FallsTo` lemmas -/

private theorem x64MoviLeaBaseR10_wp [Host] (rb : Reg64) (disp : BitVec 64) (s : MachineData)
    (hrb : rb ≠ .r10) :
    @Program.wp _ [x64MoviD .r10 disp, ins (.lea (q .r10) (x64AtBaseR10 rb))]
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.regs.get64 .r10 = s.regs.get64 rb + disp)
      (fun _ _ => False) s := by
  isel_steps
  · intro _ p; dsimp only; rw [x64AtBaseR10_interp]
  · exact ⟨rfl, rfl, rfl, fun _ _ => by dsimp only; grind, by dsimp only; grind⟩

public theorem x64AddrPrep_fallsTo [Host] {a : AddrArg Reg64} {s : MachineData}
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch) :
    @Program.wp _ (x64AddrPrep a).1
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ (x64AddrPrep a).2 s'.regs p).zeroExtend 64 =
            a.eval (x64Mach.getGpr s))
      (fun _ _ => False) s := by
  cases a with
  | baseDisp rb disp =>
    have hrb : rb ≠ .r10 := (ne_of_not_mem_x64Scratch (ha rb List.mem_cons_self)).1
    dsimp only [x64AddrPrep, x64AddrPrepIns]
    split
    · exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, fun {_} p => by
        rw [AddrExpr.interp_base_disp, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]; rfl⟩
    · refine Program.wp.mono (x64MoviLeaBaseR10_wp rb disp.toBitVec s hrb) ?_
      rintro s' ⟨hd, hs, hz, hregs, hr10⟩
      exact ⟨hd, hs, hz, hregs, fun {_} p => by rw [atReg_interp, hr10]; rfl⟩
  | baseIdxDisp rb ri sc disp =>
    have hrb := (ne_of_not_mem_x64Scratch (ha rb (by simp [AddrArg.regs]))).1
    have hri := (ne_of_not_mem_x64Scratch (ha ri (by simp [AddrArg.regs]))).1
    dsimp only [x64AddrPrep, x64AddrPrepIns]
    split
    · exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, fun {_} p => by
        rw [atSIB_interp]; rfl⟩
    · refine Program.wp.mono (x64MoviLeaBaseR10_wp rb disp.toBitVec s hrb) ?_
      rintro s' ⟨hd, hs, hz, hregs, hr10⟩
      refine ⟨hd, hs, hz, hregs, fun {_} p => ?_⟩
      rw [atSIB_interp, hr10, hregs ri hri]
      dsimp only [AddrArg.eval]
      simp only [Int64.toBitVec_zero, BitVec.add_zero]
      ac_rfl
  | imm c =>
    dsimp only [x64AddrPrep, x64AddrPrepIns]
    simp only [emitClean_cons, emitClean_nil, x64MoviI]
    isel_steps
    exact ⟨rfl, rfl, rfl, fun _ _ => by grind, fun {_} _ => by dsimp only [AddrArg.eval]; simp⟩

public theorem x64SlotAddr_fallsTo [Host] (i : Nat) (s : MachineData) :
    @Program.wp _ (x64SlotAddr i).1
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.zmms = s.zmms ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ (x64SlotAddr i).2 s'.regs p).zeroExtend 64 =
            s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i))
      (fun _ _ => False) s := by
  dsimp only [x64SlotAddr, x64SlotAddrIns]
  split
  · exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, fun {_} p => by
      rw [x64AtSp_interp, Int64_toBitVec_ofNat]⟩
  · simp only [emitClean_cons, emitClean_nil, x64MoviI]
    isel_steps
    exact ⟨rfl, rfl, rfl, fun _ _ => by grind, fun {_} p => by rw [x64AtSpR10_interp]; grind⟩

public theorem RegZmms.get512_set_ymm_same (z : RegZmms) (r : RegMm) (v : BitVec 256) :
    (z.set (.ymm r) v).get512 r = v.setWidth 512 :=
  RegZmms.get512_set_avx_same z (w := .w256) r v

public theorem RegZmms.get512_set_ymm_of_ne (z : RegZmms) {r₁ r₂ : RegMm}
    (hne : r₁ ≠ r₂) (v : BitVec 256) :
    (z.set (.ymm r₁) v).get512 r₂ = z.get512 r₂ :=
  RegZmms.get512_set_avx_of_ne z (w := .w256) hne v

public theorem RegZmms.get512_set_zmm_same (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    (z.set (.zmm r) v).get512 r = v := by
  simpa [BitVec.setWidth_eq] using RegZmms.get512_set_avx_same z (w := .w512) r v

public theorem RegZmms.get512_set_zmm_of_ne (z : RegZmms) {r₁ r₂ : RegMm}
    (hne : r₁ ≠ r₂) (v : BitVec 512) :
    (z.set (.zmm r₁) v).get512 r₂ = z.get512 r₂ :=
  RegZmms.get512_set_avx_of_ne z (w := .w512) hne v

public theorem x64Vmov_wp [Host] (w : SlotWidth) (vd vs : RegMm) (s : MachineData) :
    @Program.wp _ (x64Vmov w vd vs)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.regs = s.regs ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth w.bits = (s.zmms.get512 vs).setWidth w.bits)
      (fun _ _ => False) s := by
  cases w with
  | w64 =>
    dsimp only [x64Vmov, x64VmovIns]; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg vd vs s)) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
    dsimp only [SlotWidth.bits]
    rw [RegZmms.get512_set_xmm_same,
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]
  | w128 =>
    dsimp only [x64Vmov, x64VmovIns]; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (by
      intro _ p next jmp P hk
      simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; exact hk _ rfl)) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
    dsimp only [SlotWidth.bits]
    rw [RegZmms.get512_set_xmm_same,
      BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq]
    rfl
  | w256 =>
    dsimp only [x64Vmov, x64VmovIns]; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (by
      intro _ p next jmp P hk
      simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; exact hk _ rfl)) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _, ?_⟩
    dsimp only [SlotWidth.bits]
    rw [RegZmms.get512_set_ymm_same,
      BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq]
    rfl
  | w512 =>
    dsimp only [x64Vmov, x64VmovIns]; simp only [emitClean_cons, emitClean_nil]
    isel_steps
    refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_avx_of_ne _ _ hvr.symm _, ?_⟩
    dsimp only
    rw [RegZmms.get512_set_avx_same,
      BitVec.setWidth_setWidth_of_le _ (SlotWidth.bits_le_512 _),
      BitVec.setWidth_setWidth_of_le _ (x64W_bits_le_awBits _)]

public theorem x64Pshufd_fallsTo (vd vs : RegMm) (imm : BitVec 8) (s : MachineData) :
    Directive.FallsTo
      (x64Avx128 (.pshufd (.avx (.xmm vd)) (.avx (.xmm vs)) (.int64 (Int64.ofNat imm.toNat)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        (((s.zmms.get512 vs).setWidth 128).shuffleDwords imm)) }) := by
  intro _ _ _ _ _ hk
  have himm : (Int64.ofNat imm.toNat).toBitVec.setWidth 8 = imm := by
    rw [← take_eq_setWidth]; exact imm8_take imm
  exact IselStep.fallsTo_pshufd_reg vd vs (Int64.ofNat imm.toNat) s _ _ _ _ fun s' h =>
    hk s' (by simpa only [himm] using h)

public theorem x64Vpternlogd_fallsTo (w : SlotWidth) (vd s2 s3 : RegMm) (imm : BitVec 8)
    (s : MachineData) :
    Directive.FallsTo (x64TernlogD w vd s2 s3 imm) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        (BitVec.ternaryLogic
          ((s.zmms.get512 vd).setWidth (x64AwOf w).bits)
          ((s.zmms.get512 s2).setWidth (x64AwOf w).bits)
          ((s.zmms.get512 s3).setWidth (x64AwOf w).bits) imm)) }) :=
  IselStep.fallsTo_x64TernlogD w vd s2 s3 imm s

/-! ## 4. `x64VmoviWith` proofs (`ternaryLogic`, `0x00`, `0xFF`, `movi64`, `movi128`) -/

private theorem ternaryLogic_fold_getLsbD {w : Nat} (a b c : BitVec w) (imm : BitVec 8)
    (i : Nat) (hi : i < w) (l : List Nat) (acc : BitVec w) :
    (l.foldl (fun acc j =>
      if imm.getLsbD j then
        acc ||| ((if j / 4 % 2 == 1 then a else ~~~a) &&&
          (if j / 2 % 2 == 1 then b else ~~~b) &&&
          (if j % 2 == 1 then c else ~~~c))
      else acc) acc).getLsbD i =
    (acc.getLsbD i || l.any (fun j => imm.getLsbD j &&
      ((if j / 4 % 2 == 1 then a.getLsbD i else !a.getLsbD i) &&
       (if j / 2 % 2 == 1 then b.getLsbD i else !b.getLsbD i) &&
       (if j % 2 == 1 then c.getLsbD i else !c.getLsbD i)))) := by
  have hbit (p : Bool) (x : BitVec w) :
      (if p then x else ~~~x).getLsbD i = if p then x.getLsbD i else !x.getLsbD i := by
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, List.any_nil, Bool.or_false]
  | cons j js ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases imm.getLsbD j
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
    · simp only [↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.true_and, Bool.or_assoc,
        hbit]

public theorem getLsbD_ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (i : Nat)
    (hi : i < w) :
    (BitVec.ternaryLogic a b c imm).getLsbD i =
      imm.getLsbD (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (c.getLsbD i).toNat) := by
  dsimp only [BitVec.ternaryLogic]
  rw [ternaryLogic_fold_getLsbD a b c imm i hi (List.range 8) (0#w),
    show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> (
    simp only [List.any_cons, List.any_nil, Bool.toNat, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or, ↓reduceIte,
      beq_iff_eq, show ¬(0 = 1) by decide]; rfl)

private theorem ternaryLogic_all0 {w : Nat} (a : BitVec w) :
    BitVec.ternaryLogic a a a 0x00#8 = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternaryLogic a a a 0x00#8 i hi, BitVec.getLsbD_zero, BitVec.getLsbD_zero]

public theorem ternaryLogic_all1 {w : Nat} (a : BitVec w) :
    BitVec.ternaryLogic a a a 0xFF#8 = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternaryLogic a a a 0xFF#8 i hi, BitVec.getLsbD_allOnes, decide_eq_true hi]
  cases a.getLsbD i <;> rfl

public theorem ternaryLogic_or (a b : BitVec 128) :
    BitVec.ternaryLogic a b b 0xFE#8 = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternaryLogic a b b 0xFE#8 i hi, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

public theorem shufd_0x4e_combine128 (hi64 lo64 : BitVec 64) :
    ((hi64.setWidth 128).shuffleDwords 0x4e#8) ||| (lo64.setWidth 128) =
      (hi64 ++ lo64).cast (by decide) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.shuffleDwords, getLsbD_ofLanes _ (by decide) i hi,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have hmod : i % 32 < 32 := Nat.mod_lt i (by decide)
  have hq : i / 32 < 4 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have hdm : i = 32 * (i / 32) + i % 32 := (Nat.div_add_mod i 32).symm
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    hmod, hi, decide_true, Bool.true_and]
  have hq4 : i / 32 = 0 ∨ i / 32 = 1 ∨ i / 32 = 2 ∨ i / 32 = 3 := by
    rcases hq' : i / 32 with _ | _ | _ | _ | q
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd (hq' ▸ hq) (Nat.not_lt.mpr (Nat.le_add_left 4 q))
  rcases hq4 with hq' | hq' | hq' | hq'
  · have hi64' : i < 64 := by
      rw [hdm, hq', Nat.mul_zero, Nat.zero_add]; exact Nat.lt_trans hmod (by decide)
    have hhi0 : hi64.getLsbD (32 * 2 + i % 32) = false :=
      BitVec.getLsbD_of_ge hi64 _ (Nat.le_add_right 64 _)
    rw [hq']
    simp only [show 4 * (0 / 4) + ((0x4e#8 : BitVec 8).toNat >>> (2 * (0 % 4))) % 4 = 2 by decide,
      hhi0, Bool.and_false, Bool.false_or, hi64', ↓reduceIte]
  · have hi64' : i < 64 := by rw [hdm, hq', Nat.mul_one]; exact Nat.add_lt_add_left hmod 32
    have hhi0 : hi64.getLsbD (32 * 3 + i % 32) = false :=
      BitVec.getLsbD_of_ge hi64 _ (Nat.le_trans (by decide : 64 ≤ 96) (Nat.le_add_right 96 _))
    rw [hq']
    simp only [show 4 * (1 / 4) + ((0x4e#8 : BitVec 8).toNat >>> (2 * (1 % 4))) % 4 = 3 by decide,
      hhi0, Bool.and_false, Bool.false_or, hi64', ↓reduceIte]
  · have hge : 64 ≤ i := by rw [hdm, hq']; exact Nat.le_add_right 64 _
    have hsub : i - 64 = i % 32 := by
      conv => lhs; rw [hdm, hq']
      exact Nat.add_sub_cancel_left 64 _
    have hlt128 : i % 32 < 128 := Nat.lt_trans hmod (by decide)
    rw [hq']
    simp only [show 4 * (2 / 4) + ((0x4e#8 : BitVec 8).toNat >>> (2 * (2 % 4))) % 4 = 0 by decide,
      Nat.mul_zero, Nat.zero_add, hlt128, decide_true, Bool.true_and,
      BitVec.getLsbD_of_ge lo64 i hge, Bool.or_false, Nat.not_lt.mpr hge, ↓reduceIte, hsub]
  · have hge : 64 ≤ i := by
      rw [hdm, hq']; exact Nat.le_trans (by decide : 64 ≤ 96) (Nat.le_add_right 96 _)
    have hsub : i - 64 = 32 + i % 32 := by
      conv => lhs; rw [hdm, hq']
      rw [show 32 * 3 + i % 32 = 64 + (32 + i % 32) from Nat.add_assoc 64 32 _,
        Nat.add_sub_cancel_left]
    have hlt128 : 32 + i % 32 < 128 := Nat.lt_trans (Nat.add_lt_add_left hmod 32) (by decide)
    rw [hq']
    simp only [show 4 * (3 / 4) + ((0x4e#8 : BitVec 8).toNat >>> (2 * (3 % 4))) % 4 = 1 by decide,
      Nat.mul_one, hlt128, decide_true, Bool.true_and,
      BitVec.getLsbD_of_ge lo64 i hge, Bool.or_false, Nat.not_lt.mpr hge, ↓reduceIte, hsub]

public theorem movi128_join512 (c : BitVec 512) :
    ((c.extractLsb' 64 64 ++ c.extractLsb' 0 64).cast (by decide) : BitVec 128) =
      c.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 64
  · simp only [h, decide_true, Bool.true_and, ↓reduceIte]
  · have hge := Nat.le_of_not_lt h
    have hsub : i - 64 < 64 := Nat.sub_lt_left_of_lt_add hge hi
    simp only [h, ↓reduceIte, hsub, decide_true, Bool.true_and, Nat.add_sub_of_le hge]

public theorem x64Movi64_wp [Host] (vd : RegMm) (lo : BitVec 64) (s : MachineData) :
    @Program.wp _ (x64Movi64 vd lo)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        s'.zmms.get512 vd = (lo.setWidth 128).setWidth 512)
      (fun _ _ => False) s := by
  dsimp only [x64Movi64, x64Movi64Ins]
  simp only [emitClean_cons, emitClean_nil, x64MoviI]
  isel_steps
  exact ⟨rfl, rfl, fun _ _ => by grind,
    fun _ hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, by dsimp only; simp⟩

public theorem x64Movi128_wp [Host] (vd tmp : RegMm) (hne : tmp ≠ vd) (c : BitVec 512)
    (s : MachineData) :
    @Program.wp _ (x64Movi128 vd tmp c)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        s'.zmms.get512 vd = (c.setWidth 128).setWidth 512)
      (fun _ _ => False) s := by
  have hsplit : x64Movi128 vd tmp c =
      x64Movi64 vd (c.extractLsb' 64 64) ++
        [x64Avx128 (.pshufd (.avx (.xmm vd)) (.avx (.xmm vd))
          (.int64 (Int64.ofNat (0x4e#8 : BitVec 8).toNat)))] ++
        (x64Movi64 tmp (c.extractLsb' 0 64) ++ [x64TernlogD .w128 vd tmp tmp 0xFE#8]) := rfl
  rw [hsplit, List.append_assoc]; dsimp only [List.cons_append, List.nil_append]
  refine Program.wp.append (x64Movi64_wp vd (c.extractLsb' 64 64) s) ?_
  rintro s1 ⟨hd1, hs1, hr1, hz1, hvd1⟩
  refine Program.wp.cons (Directive.FallsTo.wp (x64Pshufd_fallsTo vd vd 0x4e#8 s1)) ?_
  rintro s2 rfl
  refine Program.wp.append (x64Movi64_wp tmp (c.extractLsb' 0 64) _) ?_
  rintro s3 ⟨hd3, hs3, hr3, hz3, htmp3⟩
  refine Program.wp.mono
    (Directive.FallsTo.wp (x64Vpternlogd_fallsTo .w128 vd tmp tmp 0xFE#8 s3)) ?_
  rintro s' rfl
  refine ⟨hd3.trans hd1, hs3.trans hs1, fun r hr => (hr3 r hr).trans (hr1 r hr),
    fun vr hvd htmp => ?_, ?_⟩
  · dsimp only
    rw [RegZmms.get512_set_avx_of_ne _ .w128 hvd.symm, hz3 vr htmp,
      RegZmms.get512_setLegacy_xmm_of_ne _ hvd.symm, hz1 vr hvd]
  · dsimp only
    rw [RegZmms.get512_set_avx_same]
    congr 1
    rw [hz3 vd hne.symm, RegZmms.get512_setLegacy_xmm, setWidth_replaceLow (by decide),
      hvd1, htmp3, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
      ternaryLogic_or, shufd_0x4e_combine128, movi128_join512]

public theorem packedBinOp32_cmpeq_self {w : AvxWidth} (a : BitVec w.bits) :
    BitVec.packedBinOp .W32 (fun x y => if x == y then BitVec.allOnes 32 else 0#32) a a =
      BitVec.allOnes w.bits := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : i % 32 < 32 := Nat.mod_lt i (by decide)
  rw [getLsbD_packedBinOp .W32 _ a a (by cases w <;> decide) i hi]
  simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_allOnes, hi, hm, decide_true]

private theorem ofLanes_256_64_const (x : BitVec 64) :
    BitVec.ofLanes .W256 .W64 (fun _ => x) = x64Splat256 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi256 : i < 256 := hi
  rw [getLsbD_ofLanes _ (by decide) i hi]
  simp only [x64Splat256, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi256, decide_true, Bool.true_and]
  by_cases h1 : i < 64
  · have h3 : i < 128 := by omega
    have h4 : i < 192 := by omega
    simp [h1, h3, h4, Nat.mod_eq_of_lt h1]
  · by_cases h2 : i < 128
    · have h3 : i < 192 := by omega
      have hge : 64 ≤ i := by omega
      have hmod : i % 64 = i - 64 := by omega
      simp [h1, h2, h3, hmod, BitVec.getLsbD_of_ge x i hge]; omega
    · by_cases h3 : i < 192
      · have hge1 : 64 ≤ i := by omega
        have hge2 : 64 ≤ i - 64 := by omega
        have hmod : i % 64 = i - 128 := by omega
        simp [h1, h2, h3, hmod, BitVec.getLsbD_of_ge x i hge1,
          BitVec.getLsbD_of_ge x (i - 64) hge2]; omega
      · have hge1 : 64 ≤ i := by omega
        have hge2 : 64 ≤ i - 64 := by omega
        have hge3 : 64 ≤ i - 128 := by omega
        have hmod : i % 64 = i - 192 := by omega
        simp [h1, h2, h3, hmod, BitVec.getLsbD_of_ge x i hge1,
          BitVec.getLsbD_of_ge x (i - 64) hge2, BitVec.getLsbD_of_ge x (i - 128) hge3]; omega

private theorem mapLanes64_allOnes_256 (f : BitVec 64 → BitVec 64) :
    BitVec.mapLanes (simdW := .W256) .W64 f (BitVec.allOnes 256) =
      x64Splat256 (f (BitVec.allOnes 64)) := by
  rw [← ofLanes_256_64_const]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi256 : i < 256 := hi
  rw [getLsbD_mapLanes .W64 _ _ (by decide) i hi, getLsbD_ofLanes _ (by decide) i hi]
  have hlane : (BitVec.allOnes 256).lane 64 (i / 64) = BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt : 64 * (i / 64) + j < 256 := by omega
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hj, hlt,
      decide_true, Bool.true_and]
  rw [hlane]

private theorem mapLanes64_allOnes_shr1 :
    BitVec.mapLanes (simdW := .W256) .W64
      (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
        x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64)
      (BitVec.allOnes 256) = x64Splat256 0x7FFFFFFFFFFFFFFF#64 := by
  rw [mapLanes64_allOnes_256]
  exact congrArg x64Splat256 (by decide)

private theorem mapLanes64_allOnes_shl63 :
    BitVec.mapLanes (simdW := .W256) .W64
      (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
        x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64)
      (BitVec.allOnes 256) = x64Splat256 0x8000000000000000#64 := by
  rw [mapLanes64_allOnes_256]
  exact congrArg x64Splat256 (by decide)

private theorem x64VmoviWith_w256_splat_wp [Host] (vd tmp : RegMm) (c : BitVec 512)
    (s : MachineData)
    (hsplat : (c.setWidth 256 == x64Splat256 ((c.setWidth 256).extractLsb' 0 64)) = true) :
    @Program.wp _ (emitClean (x64Movi64Ins vd ((c.setWidth 256).extractLsb' 0 64) ++
        [x64AvxI .w256 (.vbroadcastsd (.ymm vd) (.avx (.xmm vd)))]))
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 256 = c.setWidth 256)
      (fun _ _ => False) s := by
  let lane0 := (c.setWidth 256).extractLsb' 0 64
  have hsp : c.setWidth 256 = x64Splat256 lane0 := beq_iff_eq.mp hsplat
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  refine Program.wp.append (x64Movi64_wp vd lane0 s) ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hvd1⟩
  have hstepB : Directive.FallsTo
      (x64Avx .w256 (.vbroadcastsd (.ymm vd) (.avx (.xmm vd)))) s1
      (fun s' => s' = { s1 with zmms := (s1.zmms.set (.ymm vd)
        (BitVec.ofLanes .W256 .W64 (fun _ => (s1.zmms.get (.xmm vd)).take 64))) }) := by
    intro _ p next jmp P hk; simp only [t_step_simp]
    dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg]; exact hk _ rfl
  refine Program.wp.mono (Directive.FallsTo.wp hstepB) ?_
  rintro s' rfl
  refine ⟨hd1, hs1, hg1, fun vr h1 _ => by
    rw [RegZmms.get512_set_ymm_of_ne _ h1.symm, hv1 vr h1], ?_⟩
  rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
    BitVec.setWidth_eq, RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  dsimp only [AvxReg.base]
  rw [hvd1, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq, hsp]
  exact ofLanes_256_64_const lane0

private theorem ofLanes_512_64_const (x : BitVec 64) :
    BitVec.ofLanes .W512 .W64 (fun _ => x) = x64Splat512 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ofLanes _ (by decide) i hi]
  dsimp only [x64Splat512]
  rw [← ofLanes_256_64_const x]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases h : i < 256
  · simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
      getLsbD_ofLanes (simdW := .W256) (laneW := .W64) _ (by decide) i h]
  · have hge := Nat.le_of_not_lt h
    have hsub : i - 256 < 256 := Nat.sub_lt_left_of_lt_add hge hi
    have hsub512 := Nat.lt_trans hsub (by decide : 256 < 512)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, hsub512, decide_true,
      BitVec.getLsbD_of_ge _ _ hge, Bool.or_false,
      getLsbD_ofLanes (simdW := .W256) (laneW := .W64) _ (by decide) (i - 256) hsub]
    conv => lhs; rw [(Nat.add_sub_of_le hge).symm]
    rw [show 256 = 64 * 4 from rfl, Nat.mul_add_mod]

private theorem mapLanes64_allOnes_512 (f : BitVec 64 → BitVec 64) :
    BitVec.mapLanes (simdW := .W512) .W64 f (BitVec.allOnes 512) =
      x64Splat512 (f (BitVec.allOnes 64)) := by
  rw [← ofLanes_512_64_const]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_mapLanes .W64 _ _ (by decide) i hi, getLsbD_ofLanes _ (by decide) i hi]
  have hdiv : i / 64 < 8 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
  have hlane : (BitVec.allOnes 512).lane 64 (i / 64) = BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (64 * (i / 64)))
      (Nat.mul_succ 64 (i / 64) ▸ Nat.mul_le_mul_left 64 hdiv)
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hj, hlt,
      decide_true, Bool.true_and]
  rw [hlane]

public theorem mapLanes64_allOnes_shr1_512 :
    BitVec.mapLanes (simdW := .W512) .W64
      (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
        x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64)
      (BitVec.allOnes 512) = x64Splat512 0x7FFFFFFFFFFFFFFF#64 := by
  rw [mapLanes64_allOnes_512]
  exact congrArg x64Splat512 (by decide)

public theorem mapLanes64_allOnes_shl63_512 :
    BitVec.mapLanes (simdW := .W512) .W64
      (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
        x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64)
      (BitVec.allOnes 512) = x64Splat512 0x8000000000000000#64 := by
  rw [mapLanes64_allOnes_512]
  exact congrArg x64Splat512 (by decide)

private theorem vpternlogd_512_self_fallsTo (vd : RegMm) (imm : Int64) (s : MachineData) :
    Directive.FallsTo (x64Avx .w512 (.vpternlog .W32 (.avx (.zmm vd)) (.avx (.zmm vd))
      (.avx (.zmm vd)) (.int64 imm))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.zmm vd)
        (BitVec.ternaryLogic (s.zmms.get (.zmm vd)) (s.zmms.get (.zmm vd))
          (s.zmms.get (.zmm vd)) (imm.toBitVec.take 8))) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, ConstExpr.interp!]
  exact hk _ rfl

private theorem vpcmpeqd_256_self_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpcmpeq .W32 (.avx (.ymm vd)) (.avx (.ymm vd))
      (.avx (.ymm vd)))) s
      (fun s1 => s1 = { s with zmms := (s.zmms.set (.ymm vd) (BitVec.allOnes 256)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg,
    Width.toLaneWidth]
  erw [packedBinOp32_cmpeq_self (w := .W256)]; exact hk _ rfl

private theorem w512_allOnes_shift_wp [Host] (vd : RegMm) (isShl : Bool) (c : BitVec 512)
    (s : MachineData)
    (hc : c.setWidth 512 = x64Splat512 (cond isShl 0x8000000000000000#64 0x7FFFFFFFFFFFFFFF#64)) :
    @Program.wp _ [x64Avx .w512 (.vpternlog .W32 (.avx (.zmm vd)) (.avx (.zmm vd))
        (.avx (.zmm vd)) (.int64 0xFF)),
      x64Avx .w512 (cond isShl (.vpsll .W64 (.avx (.zmm vd)) (.avx (.zmm vd)) (.imm8 (.int64 63)))
        (.vpsrl .W64 (.avx (.zmm vd)) (.avx (.zmm vd)) (.imm8 (.int64 1))))]
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 512 = c.setWidth 512)
      (fun _ _ => False) s := by
  have h1 : Directive.FallsTo (x64Avx .w512 (.vpternlog .W32 (.avx (.zmm vd)) (.avx (.zmm vd))
      (.avx (.zmm vd)) (.int64 0xFF))) s
      (fun s1 => s1 = { s with zmms := (s.zmms.set (.zmm vd) (BitVec.allOnes 512)) }) := by
    intro _ p next jmp P hk
    exact vpternlogd_512_self_fallsTo vd 0xFF s p next jmp P fun s1 hs1 =>
      hk s1 (by rw [hs1, show ((Int64.toBitVec 0xFF).take 8) = 0xFF#8 by decide, ternaryLogic_all1])
  refine Program.wp.cons (Directive.FallsTo.wp h1) ?_
  rintro s1 rfl
  cases isShl
  · have hstep2 : Directive.FallsTo
        (x64Avx .w512 (.vpsrl .W64 (.avx (.zmm vd)) (.avx (.zmm vd)) (.imm8 (.int64 1))))
        { s with zmms := (s.zmms.set (.zmm vd) (BitVec.allOnes 512)) }
        (fun s' => s' = { s with zmms := ((s.zmms.set (.zmm vd) (BitVec.allOnes 512)).set
          (.zmm vd) (x64Splat512 0x7FFFFFFFFFFFFFFF#64)) }) := by
      intro _ p next jmp P hk; simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes (simdW := .W512) .W64 (fun x =>
          if (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat < 64 then
            x >>> (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 512) = x64Splat512 0x7FFFFFFFFFFFFFFF#64 := mapLanes64_allOnes_shr1_512
      dsimp only [Width.toLaneWidth, Width.bits]
      erw [hmap]; exact hk _ rfl
    refine Program.wp.mono (Directive.FallsTo.wp hstep2) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 => by
      rw [RegZmms.get512_set_zmm_of_ne _ h1.symm, RegZmms.get512_set_zmm_of_ne _ h1.symm], ?_⟩
    rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hc]; rfl
  · have hstep2 : Directive.FallsTo
        (x64Avx .w512 (.vpsll .W64 (.avx (.zmm vd)) (.avx (.zmm vd)) (.imm8 (.int64 63))))
        { s with zmms := (s.zmms.set (.zmm vd) (BitVec.allOnes 512)) }
        (fun s' => s' = { s with zmms := ((s.zmms.set (.zmm vd) (BitVec.allOnes 512)).set
          (.zmm vd) (x64Splat512 0x8000000000000000#64)) }) := by
      intro _ p next jmp P hk; simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes (simdW := .W512) .W64 (fun x =>
          if (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat < 64 then
            x <<< (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 512) = x64Splat512 0x8000000000000000#64 := mapLanes64_allOnes_shl63_512
      dsimp only [Width.toLaneWidth, Width.bits]
      erw [hmap]; exact hk _ rfl
    refine Program.wp.mono (Directive.FallsTo.wp hstep2) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 => by
      rw [RegZmms.get512_set_zmm_of_ne _ h1.symm, RegZmms.get512_set_zmm_of_ne _ h1.symm], ?_⟩
    rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hc]; rfl

public theorem x64VmoviWith_w512_only_vd [Host] {tmp vd : RegMm} {c : BitVec 512} {ci : List Instr}
    (hci : x64VmoviWithIns tmp .w512 vd c = some ci) (s : MachineData) :
    @Program.wp _ (emitClean ci)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 512 = c.setWidth 512)
      (fun _ _ => False) s := by
  dsimp only [x64VmoviWithIns] at hci
  split at hci
  · rename_i hz; simp only [Option.some.injEq] at hci; subst hci
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (vpternlogd_512_self_fallsTo vd 0x00 s)) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 => RegZmms.get512_set_zmm_of_ne _ h1.symm _, ?_⟩
    rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq,
      show ((Int64.toBitVec 0x00).take 8) = 0x00#8 by decide,
      ternaryLogic_all0, ← beq_iff_eq.mp hz]
  · split at hci
    · rename_i hones; simp only [Option.some.injEq] at hci; subst hci
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (vpternlogd_512_self_fallsTo vd 0xFF s)) ?_
      rintro s' rfl
      refine ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 => RegZmms.get512_set_zmm_of_ne _ h1.symm _, ?_⟩
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq,
        show ((Int64.toBitVec 0xFF).take 8) = 0xFF#8 by decide,
        ternaryLogic_all1, ← beq_iff_eq.mp hones]
    · split at hci
      · rename_i habs; simp only [Option.some.injEq] at hci; subst hci
        simp only [emitClean_cons, emitClean_nil]
        exact w512_allOnes_shift_wp vd false c s (beq_iff_eq.mp habs)
      · split at hci
        · rename_i hneg; simp only [Option.some.injEq] at hci; subst hci
          simp only [emitClean_cons, emitClean_nil]
          exact w512_allOnes_shift_wp vd true c s (beq_iff_eq.mp hneg)
        · split at hci
          · rename_i hsplat; simp only [Option.some.injEq] at hci; subst hci
            let lane0 := (c.setWidth 512).extractLsb' 0 64
            have hsp : c.setWidth 512 = x64Splat512 lane0 := beq_iff_eq.mp hsplat
            simp only [emitClean_append, emitClean_cons, emitClean_nil]
            refine Program.wp.append (x64Movi64_wp vd lane0 s) ?_
            rintro s1 ⟨hd1, hs1, hg1, hv1, hvd1⟩
            have hstepB : Directive.FallsTo
                (x64Avx .w512 (.vbroadcastsd (.zmm vd) (.avx (.xmm vd)))) s1
                (fun s' => s' = { s1 with zmms := (s1.zmms.set (.zmm vd)
                  (BitVec.ofLanes .W512 .W64 (fun _ => (s1.zmms.get (.xmm vd)).take 64))) }) := by
              intro _ p next jmp P hk; simp only [t_step_simp]
              dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg]
              exact hk _ rfl
            refine Program.wp.mono (Directive.FallsTo.wp hstepB) ?_
            rintro s' rfl
            refine ⟨hd1, hs1, hg1, fun vr h1 => by
              rw [RegZmms.get512_set_zmm_of_ne _ h1.symm, hv1 vr h1], ?_⟩
            rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, RegZmms.get_eq_setWidth,
              take_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
            dsimp only [AvxReg.base]
            rw [hvd1, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
              BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq, hsp]
            exact ofLanes_512_64_const lane0
          · cases hci

private theorem w256_allOnes_shift_wp [Host] (vd tmp : RegMm) (isShl : Bool) (c : BitVec 512)
    (s : MachineData)
    (hc : c.setWidth 256 = x64Splat256 (cond isShl 0x8000000000000000#64 0x7FFFFFFFFFFFFFFF#64)) :
    @Program.wp _ [x64Avx .w256 (.vpcmpeq .W32 (.avx (.ymm vd)) (.avx (.ymm vd))
        (.avx (.ymm vd))),
      x64Avx .w256 (cond isShl (.vpsll .W64 (.avx (.ymm vd)) (.avx (.ymm vd)) (.imm8 (.int64 63)))
        (.vpsrl .W64 (.avx (.ymm vd)) (.avx (.ymm vd)) (.imm8 (.int64 1))))]
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 256 = c.setWidth 256)
      (fun _ _ => False) s := by
  refine Program.wp.cons (Directive.FallsTo.wp (vpcmpeqd_256_self_fallsTo vd s)) ?_
  rintro s1 rfl
  cases isShl
  · have hstep2 : Directive.FallsTo
        (x64Avx .w256 (.vpsrl .W64 (.avx (.ymm vd)) (.avx (.ymm vd)) (.imm8 (.int64 1))))
        { s with zmms := (s.zmms.set (.ymm vd) (BitVec.allOnes 256)) }
        (fun s' => s' = { s with zmms := ((s.zmms.set (.ymm vd) (BitVec.allOnes 256)).set
          (.ymm vd) (x64Splat256 0x7FFFFFFFFFFFFFFF#64)) }) := by
      intro _ p next jmp P hk; simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes (simdW := .W256) .W64 (fun x =>
          if (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat < 64 then
            x >>> (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 256) = x64Splat256 0x7FFFFFFFFFFFFFFF#64 := mapLanes64_allOnes_shr1
      dsimp only [Width.toLaneWidth, Width.bits]
      erw [hmap]; exact hk _ rfl
    refine Program.wp.mono (Directive.FallsTo.wp hstep2) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 _ => by
      rw [RegZmms.get512_set_ymm_of_ne _ h1.symm, RegZmms.get512_set_ymm_of_ne _ h1.symm], ?_⟩
    rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, hc]; rfl
  · have hstep2 : Directive.FallsTo
        (x64Avx .w256 (.vpsll .W64 (.avx (.ymm vd)) (.avx (.ymm vd)) (.imm8 (.int64 63))))
        { s with zmms := (s.zmms.set (.ymm vd) (BitVec.allOnes 256)) }
        (fun s' => s' = { s with zmms := ((s.zmms.set (.ymm vd) (BitVec.allOnes 256)).set
          (.ymm vd) (x64Splat256 0x8000000000000000#64)) }) := by
      intro _ p next jmp P hk; simp only [t_step_simp]
      dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp,
        MachineData.setAvx, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes (simdW := .W256) .W64 (fun x =>
          if (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat < 64 then
            x <<< (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 256) = x64Splat256 0x8000000000000000#64 := mapLanes64_allOnes_shl63
      dsimp only [Width.toLaneWidth, Width.bits]
      erw [hmap]; exact hk _ rfl
    refine Program.wp.mono (Directive.FallsTo.wp hstep2) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 _ => by
      rw [RegZmms.get512_set_ymm_of_ne _ h1.symm, RegZmms.get512_set_ymm_of_ne _ h1.symm], ?_⟩
    rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, hc]; rfl

public theorem x64VmoviWith_wp [Host] {tmp : RegMm} {w : SlotWidth} {vd : RegMm} {c : BitVec 512}
    {code : List Directive} (hcode : x64VmoviWith tmp w vd c = some code) (hne : tmp ≠ vd)
    (s : MachineData) :
    @Program.wp _ code
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth w.bits = c.setWidth w.bits)
      (fun _ _ => False) s := by
  dsimp only [x64VmoviWith] at hcode
  obtain ⟨ci, hci, rfl⟩ := emitCleanOpt_eq_some.mp hcode
  cases w with
  | w64 =>
    dsimp only [x64VmoviWithIns] at hci; simp only [Option.some.injEq] at hci; subst hci
    refine Program.wp.mono (x64Movi64_wp vd (c.extractLsb' 0 64) s) ?_
    rintro s' ⟨hd, hs, hg, hv, hvd⟩
    refine ⟨hd, hs, hg, fun vr h1 _ => hv vr h1, ?_⟩
    dsimp only [SlotWidth.bits]
    rw [hvd, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]
  | w128 =>
    dsimp only [x64VmoviWithIns] at hci; simp only [Option.some.injEq] at hci; subst hci
    refine Program.wp.mono (x64Movi128_wp vd tmp hne c s) ?_
    rintro s' ⟨hd, hs, hg, hv, hvd⟩
    refine ⟨hd, hs, hg, hv, ?_⟩
    dsimp only [SlotWidth.bits]
    rw [hvd, BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq]
  | w256 =>
    dsimp only [x64VmoviWithIns] at hci
    split at hci
    · rename_i hz; simp only [Option.some.injEq] at hci; subst hci
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (by
        intro _ p next jmp P hk; simp only [t_step_simp]
        dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
          MachineData.setAvxReg]
        exact hk _ rfl)) ?_
      rintro s' rfl
      refine ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 _ => RegZmms.get512_set_ymm_of_ne _ h1.symm _, ?_⟩
      dsimp only [SlotWidth.bits]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.xor_self, ← beq_iff_eq.mp hz, BitVec.setWidth_eq]
    · split at hci
      · rename_i hones; simp only [Option.some.injEq] at hci; subst hci
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (vpcmpeqd_256_self_fallsTo vd s)) ?_
        rintro s' rfl
        refine ⟨rfl, rfl, fun _ _ => rfl,
          fun vr h1 _ => RegZmms.get512_set_ymm_of_ne _ h1.symm _, ?_⟩
        dsimp only [SlotWidth.bits]
        rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
          BitVec.setWidth_eq, ← beq_iff_eq.mp hones]
      · split at hci
        · rename_i habs; simp only [Option.some.injEq] at hci; subst hci
          simp only [emitClean_cons, emitClean_nil]
          exact w256_allOnes_shift_wp vd tmp false c s (beq_iff_eq.mp habs)
        · split at hci
          · rename_i hneg; simp only [Option.some.injEq] at hci; subst hci
            simp only [emitClean_cons, emitClean_nil]
            exact w256_allOnes_shift_wp vd tmp true c s (beq_iff_eq.mp hneg)
          · split at hci
            · rename_i hsplat; simp only [Option.some.injEq] at hci; subst hci
              exact x64VmoviWith_w256_splat_wp vd tmp c s hsplat
            · cases hci
  | w512 =>
    refine Program.wp.mono (x64VmoviWith_w512_only_vd hci s) ?_
    rintro s' ⟨hd, hs, hg, hv, hvd⟩
    exact ⟨hd, hs, hg, fun vr h1 _ => hv vr h1, hvd⟩

/-! ## 5. Slot `bytes64` / `Int.toBytes` bridge lemmas -/

public theorem array64_eq_bytes64 (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytes64 xs).At a) :=
  LeanQbe.T.array64_eq_bytes64 a xs h

public theorem bytes64_unpackSlotWords (w : SlotWidth) (bv : BitVec 512) :
    bytes64 (unpackSlotWords w bv) =
      Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt :=
  LeanQbe.T.bytes64_unpackSlotWords w bv

/-! ## 6. `VecTarget` non-op specifications & `NoLab` theorems -/

public theorem x64Vmov_spec {h : Host} {k : Nat} {w : SlotWidth} {vd vs : RegMm} {s : MachineData}
    {post : MachineState → Prop} :
    x64Mach.FallsTo x64CondReads h k (x64Vmov w vd vs) [] [vd] FlagMask.none s
      (fun s' => (x64Mach.getVec s' vd).setWidth w.bits = (x64Mach.getVec s vs).setWidth w.bits ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  apply vecFallsTo_of_wp
  refine Program.wp.mono (x64Vmov_wp w vd vs s) ?_
  rintro s' ⟨hd, hst, hg, hz, hval⟩
  exact ⟨⟨hval, hd⟩, vecFrame_upd (fun r _ => by rw [hg])
    (fun vr hvr => hz vr (fun e => hvr (by simp [e]))) (Or.inr hst)⟩

public theorem x64Vmovi_spec {h : Host} {k : Nat} {w : SlotWidth} {vd : RegMm} {c : BitVec 512}
    {code : List Directive} {s : MachineData} {post : MachineState → Prop}
    (hcode : x64Vmovi w vd c = some code) (hvd : vd ∉ x64VecScratch) :
    x64Mach.FallsTo x64CondReads h k code x64Scratch (vd :: x64VecScratch) FlagMask.none s
      (fun s' => (x64Mach.getVec s' vd).setWidth w.bits = c.setWidth w.bits ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  have hne : .mm14 ≠ vd := (ne_of_not_mem_x64VecScratch hvd).1.symm
  apply vecFallsTo_of_wp
  refine Program.wp.mono (x64VmoviWith_wp hcode hne s) ?_
  rintro s' ⟨hdmem, hst, hgpr, hv, hvd_val⟩
  refine ⟨⟨hvd_val, hdmem⟩, vecFrame_upd (fun r hr => ?_) (fun vr hvr => ?_) (Or.inr hst)⟩
  · exact hgpr r (ne_of_not_mem_x64Scratch hr).1
  · rw [List.mem_cons, not_or] at hvr
    exact hv vr hvr.1 (ne_of_not_mem_x64VecScratch hvr.2).1

private theorem vmovOut64_mem_fallsTo (addr : AddrExpr) (a : BitVec 64) (vs : RegMm)
    (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : ∃ i, Mem.loadInt s.dmem a 8 = some i) :
    Directive.FallsTo (x64Avx128 (.vmovOut .W64 (.mem addr) (.xmm vs))) s
      (fun s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        s'.dmem = Mem.storeInt s.dmem a 8 ((s.zmms.get512 vs).setWidth 64).toInt) := by
  obtain ⟨i, hi⟩ := hload
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, MachineData.set]
  simp only [t_step_simp, haddr p]
  rw [store_All_of_loadInt _ _ .W64 _ _ _ i hi, RegZmms.get_eq_setWidth, AvxReg.base,
    take_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide)]
  exact hk _ ⟨rfl, rfl, rfl, rfl⟩

private theorem vmovups128_store_fallsTo (addr : AddrExpr) (a : BitVec 64) (vs : RegMm)
    (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : ∃ i, Mem.loadInt s.dmem a 16 = some i) :
    Directive.FallsTo (x64Avx128 (.vmovups (.mem addr) (.avx (.xmm vs)))) s
      (fun s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        s'.dmem = Mem.storeInt s.dmem a 16 ((s.zmms.get512 vs).setWidth 128).toInt) := by
  obtain ⟨i, hi⟩ := hload
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx]
  simp only [t_step_simp, haddr p]
  rw [storeAvx_All_of_loadInt _ _ .W128 _ _ _ i hi, RegZmms.get_eq_setWidth, AvxReg.base]
  exact hk _ ⟨rfl, rfl, rfl, rfl⟩

private theorem vmovups128_load_fallsTo (addr : AddrExpr) (a : BitVec 64) (vd : RegMm) (i : Int)
    (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 16 = some i) :
    Directive.FallsTo (x64Avx128 (.vmovups (.avx (.xmm vd)) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd) (BitVec.ofInt 128 i)) }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [loadAvx_All_of_loadInt _ _ .W128 _ _ i hload]
  exact hk _ rfl

private theorem vmovdqu32_store_fallsTo (w : SlotWidth) (hne : w ≠ .w64) (addr : AddrExpr)
    (a : BitVec 64) (vs : RegMm) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : ∃ i, Mem.loadInt s.dmem a (8 * w.slots) = some i) :
    Directive.FallsTo (x64Avx w (.vmovdqu32 (.mem addr) (.avx (x64AvxRegOf w vs)))) s
      (fun s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        s'.dmem = Mem.storeInt s.dmem a (8 * w.slots)
          ((s.zmms.get512 vs).setWidth (64 * w.slots)).toInt) := by
  obtain ⟨i, hi⟩ := hload
  have hbytes : (x64AwOf w).bytes = 8 * w.slots := x64AwOf_bytes_of_ne_w64 hne
  have hbits : (x64AwOf w).bits = 64 * w.slots := by
    rw [x64AwOf_bits_of_ne_w64 hne, SlotWidth.bits_eq_64_mul_slots]
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx]
  simp only [t_step_simp, haddr p]
  rw [storeAvx_All_of_loadInt _ _ (x64AwOf w) _ _ _ i (hbytes ▸ hi), hbytes,
    RegZmms.get_eq_setWidth, x64AvxRegOf_base, hbits]
  exact hk _ ⟨rfl, rfl, rfl, rfl⟩

private theorem vmovIn64_mem_fallsTo (addr : AddrExpr) (a : BitVec 64) (vd : RegMm) (i : Int)
    (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 8 = some i) :
    Directive.FallsTo (x64Avx128 (.vmovIn .W64 (.xmm vd) (.mem addr))) s
      (fun s' =>
        s' = { s with zmms := s.zmms.set (.xmm vd) ((BitVec.ofInt 64 i).setWidth 128) }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, RegOrMem.interp, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [load_All_of_loadInt _ _ .W64 _ _ i hload, BitVec.zeroExtend_eq_setWidth]
  exact hk _ rfl

private theorem vmovups256_store_fallsTo (addr : AddrExpr)
    (a : BitVec 64) (vs : RegMm) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : ∃ i, Mem.loadInt s.dmem a 32 = some i) :
    Directive.FallsTo (x64Avx .w256 (.vmovups (.mem addr) (.avx (.ymm vs)))) s
      (fun s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        s'.dmem = Mem.storeInt s.dmem a 32
          ((s.zmms.get512 vs).setWidth 256).toInt) := by
  obtain ⟨i, hi⟩ := hload
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx]
  simp only [t_step_simp, haddr p]
  rw [storeAvx_All_of_loadInt _ _ .W256 _ _ _ i hi, RegZmms.get_eq_setWidth]
  exact hk _ ⟨rfl, rfl, rfl, rfl⟩

private theorem vmovups256_load_fallsTo (addr : AddrExpr)
    (a : BitVec 64) (vd : RegMm) (i : Int) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 32 = some i) :
    Directive.FallsTo (x64Avx .w256 (.vmovups (.avx (.ymm vd)) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd) (BitVec.ofInt 256 i)) }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [loadAvx_All_of_loadInt _ _ .W256 _ _ i hload]
  exact hk _ rfl

private theorem vmovdqu32_load_fallsTo (w : SlotWidth) (hne : w ≠ .w64) (addr : AddrExpr)
    (a : BitVec 64) (vd : RegMm) (i : Int) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a (8 * w.slots) = some i) :
    Directive.FallsTo (x64Avx w (.vmovdqu32 (.avx (x64AvxRegOf w vd)) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (x64AvxRegOf w vd)
        (BitVec.ofInt (x64AwOf w).bits i)) }) := by
  have hbytes : (x64AwOf w).bytes = 8 * w.slots := x64AwOf_bytes_of_ne_w64 hne
  intro _ p next jmp P hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [loadAvx_All_of_loadInt _ _ (x64AwOf w) _ _ i (hbytes ▸ hload)]
  exact hk _ rfl

private theorem x64Vmem_store_fallsTo {h : Host} {k : Nat} (w : SlotWidth) (pre : List Directive)
    (addr : AddrExpr) (a : BitVec 64) (vs : RegMm) (s : MachineData) {post : MachineState → Prop}
    (hpre : @Program.wp h pre
      (fun s1 => s1.dmem = s.dmem ∧ s1.status = s.status ∧ s1.zmms = s.zmms ∧
        (∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) ∧
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ addr s1.regs p).zeroExtend 64 = a)
      (fun _ _ => False) s)
    (hload : ∃ i, Mem.loadInt s.dmem a (8 * w.slots) = some i) :
    x64Mach.FallsTo x64CondReads h k (pre ++ [x64VmemDir false w vs addr])
      x64Scratch x64VecScratch FlagMask.none s
      (fun s' => s'.dmem = Mem.storeInt s.dmem a (8 * w.slots)
        ((s.zmms.get512 vs).setWidth (64 * w.slots)).toInt) post := by
  apply vecFallsTo_of_wp
  refine Program.wp.append hpre ?_
  rintro s1 ⟨hdmem1, hst1, hzmms1, hgpr1, haddr1⟩
  have hload1 : ∃ i, Mem.loadInt s1.dmem a (8 * w.slots) = some i := hdmem1 ▸ hload
  have hst : @Program.wp h [x64VmemDir false w vs addr]
      (fun s' => s'.regs = s1.regs ∧ s'.zmms = s1.zmms ∧ s'.status = s1.status ∧
        s'.dmem = Mem.storeInt s1.dmem a (8 * w.slots)
          ((s1.zmms.get512 vs).setWidth (64 * w.slots)).toInt)
      (fun _ _ => False) s1 := by
    cases w with
    | w64 =>
      exact Directive.FallsTo.wp (vmovOut64_mem_fallsTo addr a vs s1 (fun {_} p => haddr1 p) hload1)
    | w128 =>
      exact Directive.FallsTo.wp
        (vmovups128_store_fallsTo addr a vs s1 (fun {_} p => haddr1 p) hload1)
    | w256 =>
      exact Directive.FallsTo.wp
        (vmovups256_store_fallsTo addr a vs s1 (fun {_} p => haddr1 p) hload1)
    | w512 =>
      exact Directive.FallsTo.wp
        (vmovdqu32_store_fallsTo _ (by decide) addr a vs s1 (fun {_} p => haddr1 p) hload1)
  refine Program.wp.mono hst ?_
  rintro s' ⟨hg', hv', hst', hdmem'⟩
  refine ⟨by rw [hdmem', hdmem1, hzmms1], vecFrame_upd
    (fun r hr => hg' ▸ hgpr1 r (ne_of_not_mem_x64Scratch hr).1)
    (fun v _ => by rw [hv', hzmms1]) (Or.inr (hst'.trans hst1))⟩

private theorem x64Vmem_load_fallsTo {h : Host} {k : Nat} (w : SlotWidth) (pre : List Directive)
    (addr : AddrExpr) (a : BitVec 64) (vd : RegMm) (i : Int) (s : MachineData)
    {post : MachineState → Prop}
    (hpre : @Program.wp h pre
      (fun s1 => s1.dmem = s.dmem ∧ s1.status = s.status ∧ s1.zmms = s.zmms ∧
        (∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) ∧
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ addr s1.regs p).zeroExtend 64 = a)
      (fun _ _ => False) s)
    (hload : Mem.loadInt s.dmem a (8 * w.slots) = some i) :
    x64Mach.FallsTo x64CondReads h k (pre ++ [x64VmemDir true w vd addr])
      x64Scratch (vd :: x64VecScratch) FlagMask.none s
      (fun s' => (x64Mach.getVec s' vd).setWidth w.bits = BitVec.ofInt w.bits i ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  apply vecFallsTo_of_wp
  refine Program.wp.append hpre ?_
  rintro s1 ⟨hdmem1, hst1, hzmms1, hgpr1, haddr1⟩
  have hload1 : Mem.loadInt s1.dmem a (8 * w.slots) = some i := hdmem1 ▸ hload
  have hld : @Program.wp h [x64VmemDir true w vd addr]
      (fun s' => s'.dmem = s1.dmem ∧ s'.status = s1.status ∧ s'.regs = s1.regs ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s1.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth w.bits = BitVec.ofInt w.bits i)
      (fun _ _ => False) s1 := by
    cases w with
    | w64 =>
      refine Program.wp.mono (Directive.FallsTo.wp
        (vmovIn64_mem_fallsTo addr a vd i s1 (fun {_} p => haddr1 p) hload1)) ?_
      rintro s' rfl
      refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
      rw [RegZmms.get512_set_xmm_same]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [show j < 64 from hj]
    | w128 =>
      refine Program.wp.mono (Directive.FallsTo.wp
        (vmovups128_load_fallsTo addr a vd i s1 (fun {_} p => haddr1 p) hload1)) ?_
      rintro s' rfl
      refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, ?_⟩
      rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512),
        BitVec.setWidth_eq]
    | w256 =>
      refine Program.wp.mono (Directive.FallsTo.wp
        (vmovups256_load_fallsTo addr a vd i s1 (fun {_} p => haddr1 p) hload1)) ?_
      rintro s' rfl
      refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _, ?_⟩
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq]
    | w512 =>
      refine Program.wp.mono (Directive.FallsTo.wp
        (vmovdqu32_load_fallsTo _ (by decide) addr a vd i s1 (fun {_} p => haddr1 p) hload1)) ?_
      rintro s' rfl
      refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_avx_of_ne _ _ hvr.symm _, ?_⟩
      rw [RegZmms.get512_set_avx_same, BitVec.setWidth_setWidth_of_le _ (SlotWidth.bits_le_512 _),
        LeanQbe.T.setWidth_ofInt_of_eq (x64AwOf_bits_of_ne_w64 (by decide)).symm]
  refine Program.wp.mono hld ?_
  rintro s' ⟨hd', hst', hg', hz', hval⟩
  refine ⟨⟨hval, hd'.trans hdmem1⟩, vecFrame_upd
    (fun r hr => hg' ▸ hgpr1 r (ne_of_not_mem_x64Scratch hr).1)
    (fun v hv => by
      rw [List.mem_cons, not_or] at hv
      rw [hz' v hv.1, hzmms1])
    (Or.inr (hst'.trans hst1))⟩

public theorem x64VslotSt_spec {h : Host} {k : Nat} {w : SlotWidth} {i : Nat} {vr : RegMm}
    {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (_hvr : vr ∉ x64VecScratch) (_hsp : True)
    (hmem : s.dmem =⋆ region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) (8 * w.slots) ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64VslotSt w i vr) x64Scratch x64VecScratch FlagMask.none s
      (fun s' => s'.dmem =⋆
        array64 (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i))
          (unpackSlotWords w (x64Mach.getVec s vr)) ⋆ G) post := by
  let a := s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)
  obtain ⟨bs, hbs_len, hbs_mem⟩ := region_sep_elim hmem
  have hslots_le : 8 * w.slots ≤ 2 ^ 64 := by cases w <;> decide
  have hload : Mem.loadInt s.dmem a (8 * w.slots) = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs a (8 * w.slots) G s.dmem hbs_mem hbs_len hslots_le
  have harr : array64 a (unpackSlotWords w (x64Mach.getVec s vr)) =
      Eq ((Int.toBytes (8 * w.slots)
        ((x64Mach.getVec s vr).setWidth (64 * w.slots)).toInt).At a) := by
    rw [array64_eq_bytes64 a _ (by rw [unpackSlotWords_length]; exact hslots_le),
      bytes64_unpackSlotWords]
  dsimp only [x64VslotSt, x64VslotStIns]
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  refine (x64Vmem_store_fallsTo w (x64SlotAddr i).1 (x64SlotAddr i).2 a vr s
    (x64SlotAddr_fallsTo i s) ⟨_, hload⟩).conseq fun s' hd' _ => ?_
  rw [harr, hd']
  exact Mem.storeInt_sep a (8 * w.slots) bs G s.dmem ⟨hbs_mem, hbs_len⟩ _

public theorem x64VslotLd_spec {h : Host} {k : Nat} {w : SlotWidth} {i : Nat} {vd : RegMm}
    {bv : BitVec 512} {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (_hvd : vd ∉ x64VecScratch) (_hsp : True)
    (hmem : s.dmem =⋆
      array64 (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) (unpackSlotWords w bv) ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64VslotLd w vd i) x64Scratch (vd :: x64VecScratch)
      FlagMask.none s
      (fun s' => (x64Mach.getVec s' vd).setWidth w.bits = bv.setWidth w.bits ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  let a := s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)
  have hslots_le : 8 * w.slots ≤ 2 ^ 64 := by cases w <;> decide
  have harr : array64 a (unpackSlotWords w bv) =
      Eq ((Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt).At a) := by
    rw [array64_eq_bytes64 a _ (by rw [unpackSlotWords_length]; exact hslots_le),
      bytes64_unpackSlotWords]
  have hmem_bs : (Eq ((Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt).At a) ⋆ G)
      s.dmem := by rwa [← harr]
  have hload : Mem.loadInt s.dmem a (8 * w.slots) =
      some (Int.ofBytes (Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt)) :=
    Mem.loadInt_sep _ a (8 * w.slots) G s.dmem hmem_bs (Int.toBytes_length _ _) hslots_le
  dsimp only [x64VslotLd, x64VslotLdIns]
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  refine (x64Vmem_load_fallsTo w (x64SlotAddr i).1 (x64SlotAddr i).2 a vd _ s
    (x64SlotAddr_fallsTo i s) hload).conseq fun s' ⟨hv, hm⟩ _ => ⟨?_, hm⟩
  rw [hv, show w.bits = 64 * w.slots from SlotWidth.bits_eq_64_mul_slots w,
    BitVec.ofInt_ofBytes_toBytes (64 * w.slots) (8 * w.slots) (by rw [← Nat.mul_assoc])]

private theorem x64VmemOp_unpack {t : Ty} {a : AddrArg Reg64} {ins : Option (List Instr × FlagMask)}
    {c : List Directive} {clob : FlagMask} {r : RegMm} {isLoad : Bool}
    (hv : emitCleanPair ins = some (c, clob))
    (hdef : ins = (if !x64AddrValid a then none else (x64VecSlotWidth t).map fun w =>
      let (pre, addr) := x64AddrPrepIns a; (pre ++ [x64VmemI isLoad w r addr], maskNone))) :
    ∃ w, x64VecSlotWidth t = some w ∧ clob = maskNone ∧
      c = (x64AddrPrep a).1 ++ [x64VmemDir isLoad w r (x64AddrPrep a).2] := by
  subst hdef
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hv
  peel1 hci
  peel1 hci => w hw
  rcases hci with ⟨rfl, rfl⟩
  exact ⟨w, rfl, rfl, by simp [emitClean_append, emitClean_cons, emitClean_nil, x64AddrPrep]⟩

public theorem x64Vload_spec {h : Host} {k : Nat} {t : Ty} {vd : RegMm} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} {val : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hv : x64Vload t vd a = some (c, clob)) (_hvd : vd ∉ x64VecScratch)
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hload : loadVal (x64Mach.mem s) t (a.eval (x64Mach.getGpr s)) = some val) :
    x64Mach.FallsTo x64CondReads h k c x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => VecHolds (x64Mach.getVec s' vd) t val ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  obtain ⟨w, hw, rfl, rfl⟩ := x64VmemOp_unpack hv rfl
  have hbytes := x64VecSlotWidth_bytes hw
  have hbits := x64VecSlotWidth_bits_eq hw
  have hle512 := x64VecSlotWidth_le_512 hw
  have hload_eq : ∃ i_mem, Mem.loadInt s.dmem (a.eval s.regs.get64) t.bytes = some i_mem ∧
      val = ofBits t (BitVec.ofInt t.size i_mem) := by
    rcases x64VecSlotWidth_pair_or_f64 hw with rfl | ⟨x, y, rfl⟩ <;> (
      simp only [loadVal, Option.bind_eq_some_iff, Option.some.injEq] at hload
      obtain ⟨i_mem, hi_mem, rfl⟩ := hload; exact ⟨i_mem, hi_mem, rfl⟩)
  obtain ⟨i_mem, hi_mem, rfl⟩ := hload_eq
  have hmem_load : Mem.loadInt s.dmem (a.eval s.regs.get64) (8 * w.slots) = some i_mem := by
    rw [← hbytes]; exact hi_mem
  refine (x64Vmem_load_fallsTo w (x64AddrPrep a).1 (x64AddrPrep a).2
    (a.eval s.regs.get64) vd i_mem s (x64AddrPrep_fallsTo ha) hmem_load).conseq
    fun s' ⟨hvd', hm⟩ _ => ⟨⟨hle512, ?_⟩, hm⟩
  have hset := congrArg (BitVec.setWidth t.size) hvd'
  rw [BitVec.setWidth_setWidth_of_le _ (hbits ▸ le_refl _),
    LeanQbe.T.setWidth_ofInt_of_eq hbits.symm] at hset
  simpa only [toBits_ofBits] using hset

public theorem x64Vstore_spec {h : Host} {k : Nat} {t : Ty} {vs : RegMm} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} {val : Val t} {s : MachineData}
    {post : MachineState → Prop}
    (hv : x64Vstore t vs a = some (c, clob)) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (_hvs : vs ∉ x64VecScratch) (hhold : VecHolds (x64Mach.getVec s vs) t val)
    (hsok : storeOk (x64Mach.mem s) t (a.eval (x64Mach.getGpr s))) :
    x64Mach.FallsTo x64CondReads h k c x64Scratch x64VecScratch clob s
      (fun s' => x64Mach.mem s' = storeMem (x64Mach.mem s) t (a.eval (x64Mach.getGpr s)) val)
      post := by
  obtain ⟨w, hw, rfl, rfl⟩ := x64VmemOp_unpack hv rfl
  have hbytes := x64VecSlotWidth_bytes hw
  have hbits := x64VecSlotWidth_bits_eq hw
  have hb8 := x64VecSlotWidth_size_bytes hw
  obtain ⟨i_mem, hi_mem⟩ := hsok
  have hmem_load : Mem.loadInt s.dmem (a.eval s.regs.get64) (8 * w.slots) = some i_mem := by
    rw [← hbytes]; exact hi_mem
  refine (x64Vmem_store_fallsTo w (x64AddrPrep a).1 (x64AddrPrep a).2
    (a.eval s.regs.get64) vs s (x64AddrPrep_fallsTo ha) ⟨_, hmem_load⟩).conseq
    fun s' hd' _ => ?_
  change s'.dmem = storeMem s.dmem t (a.eval (x64Mach.getGpr s)) val
  rw [hd']; simp only [storeMem]; congr 1
  · exact hbytes.symm
  · have hsz : 64 * w.slots = 8 * t.bytes := by rw [← SlotWidth.bits_eq_64_mul_slots, hbits, hb8]
    have hts : t.size = 64 * w.slots := by rw [← hbits, SlotWidth.bits_eq_64_mul_slots]
    refine LeanQbe.T.toInt_eq_of_cast hsz ((s.zmms.get512 vs).setWidth (64 * w.slots))
      ((toBits t val).setWidth (8 * t.bytes)) ?_
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have h2 := congrArg (fun bv => bv.getLsbD j) hhold.2
    have hj64s : j < 64 * w.slots := hsz ▸ hj
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_setWidth, hj64s, decide_true, Bool.true_and,
      hb8, hts] at h2 ⊢
    exact h2

/-! ## 7. `NoLab` theorems (part 1) -/

section NoLab

public theorem x64Vmov_noLab (w : SlotWidth) (vd vs : RegMm) (l : Sym) :
    Kraken.Directive.label l ∉ x64Vmov w vd vs := by nolab_auto
public theorem x64Vmovi_noLab {w : SlotWidth} {vd : RegMm} {c : BitVec 512} {code : List Directive}
    (h : x64Vmovi w vd c = some code) (l : Sym) : Kraken.Directive.label l ∉ code := by nolab_auto
public theorem x64VslotSt_noLab (w : SlotWidth) (i : Nat) (vs : RegMm) (l : Sym) :
    Kraken.Directive.label l ∉ x64VslotSt w i vs := by nolab_auto
public theorem x64VslotLd_noLab (w : SlotWidth) (vd : RegMm) (i : Nat) (l : Sym) :
    Kraken.Directive.label l ∉ x64VslotLd w vd i := by nolab_auto
public theorem x64Vload_noLab {t : Ty} {vd : RegMm} {a : AddrArg Reg64} {c : List Directive}
    {clob : FlagMask} (h : x64Vload t vd a = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto
public theorem x64Vstore_noLab {t : Ty} {vs : RegMm} {a : AddrArg Reg64} {c : List Directive}
    {clob : FlagMask} (h : x64Vstore t vs a = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

end NoLab

end LeanQbe.T.Amd64
