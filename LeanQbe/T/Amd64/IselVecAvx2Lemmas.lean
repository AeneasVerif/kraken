module

public import LeanQbe.T.Amd64.IselVecF64Lemmas
import LeanQbe.T.Logic.PeelTactics

/-!
# SysV x64 AVX2 `v4f64` & Pure-XMM Bitwise Soundness (`IselVecAvx2Lemmas`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `x64Mach.FallsTo` soundness for:
* Pure-VEX bitwise `.and` / `.xor` on `f64`, `v2f64`, and `v4f64`.
* VEX256 `v4f64` `.fadd` (`vaddpd`), `.fsub` (`vsubpd`), `.fmul` (`vmulpd`), `.ffma`
  (`vfmadd231pd`), `.fabs`, and `.fneg`.
* VEX128/VEX256 `mkpair` / `unpair` bridges between `f64`, `v2f64`, and `v4f64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open scoped LeanQbe.T.BvHom

/-! ## 1. `RegMm` BEq & `v2f64` / `v4f64` Bit-Layout Helpers -/

private theorem regMm_beq_self (r : RegMm) : (r == r) = true := by
  cases r <;> rfl

private theorem setWidth_512_128_64_local (v : BitVec 64) :
    ((v.setWidth 128).setWidth 512).setWidth 64 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]

private theorem packedBinOp64_recombine (r0 r1 r2 r3 : BitVec 64) (z : BitVec 0) :
    BitVec.setWidth 256
      (BitVec.setWidth 192
        (BitVec.setWidth 128
          (BitVec.setWidth 64 (z ++ r3) ++ r2) ++ r1) ++ r0) =
    toBits (Ty.vec 2 f64) ((r0, r1), (r2, r3)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Ty.vec, toBits, Ty.size, Fmt.width, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_cast, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 64
  · simp [h1, show i < 128 by omega]
  · by_cases h2 : i < 128
    · simp [h1, h2, show i - 64 < 64 by omega, show i - 64 < 192 by omega]
    · by_cases h3 : i < 192
      · have heq : i - 64 - 64 = i - 128 := by omega
        simp [h1, h2, show ¬(i - 64 < 64) by omega, show i - 64 < 192 by omega,
          heq, show i - 128 < 64 by omega, show i - 128 < 128 by omega]
      · have heq : i - 64 - 64 - 64 = i - 128 - 64 := by omega
        simp [h1, h2, show ¬(i - 64 < 64) by omega, show i - 64 < 192 by omega,
          show ¬(i - 64 - 64 < 64) by omega, show i - 64 - 64 < 128 by omega,
          heq, show i - 128 - 64 < 64 by omega, show ¬(i - 128 < 64) by omega]

private theorem toBits_v4f64_lanes (x0 x1 x2 x3 : BitVec 64) :
    (toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).take 64 = x0 ∧
    ((toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).drop 64).take 64 = x1 ∧
    (((toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).drop 64).drop 64).take 64 = x2 ∧
    ((((toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).drop 64).drop 64).drop 64).take 64 = x3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_bit_grind [Ty.vec, toBits, BitVec.take, BitVec.drop]

private theorem packedBinOp64_v4f64 (f : BitVec 64 → BitVec 64 → BitVec 64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    BitVec.packedBinOp 64 f
      (toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)))
      (toBits (Ty.vec 2 f64) ((b0, b1), (b2, b3))) =
    toBits (Ty.vec 2 f64) ((f a0 b0, f a1 b1), (f a2 b2, f a3 b3)) := by
  unfold BitVec.packedBinOp BitVec.ofLanes BitVec.lane
  have h4 : (Ty.vec 2 f64).size / 64 = 4 := rfl
  rw [h4]
  simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil]
  have he : ∀ (x0 x1 x2 x3 : BitVec 64),
      (toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).extractLsb' 0 64 = x0 ∧
      (toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).extractLsb' 64 64 = x1 ∧
      (toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).extractLsb' 128 64 = x2 ∧
      (toBits (Ty.vec 2 f64) ((x0, x1), (x2, x3))).extractLsb' 192 64 = x3 := by
    intro x0 x1 x2 x3; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_bit_grind [Ty.vec, toBits]
  obtain ⟨ha0, ha1, ha2, ha3⟩ := he a0 a1 a2 a3
  obtain ⟨hb0, hb1, hb2, hb3⟩ := he b0 b1 b2 b3
  simp only [Nat.mul_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
  bv_bit_grind [Ty.vec, toBits]

private theorem packedTerOp64_v4f64 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    BitVec.packedTerOp 64 f
      (toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)))
      (toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)))
      (toBits (Ty.vec 2 f64) ((b0, b1), (b2, b3))) =
    toBits (Ty.vec 2 f64) ((f c0 a0 b0, f c1 a1 b1), (f c2 a2 b2, f c3 a3 b3)) := by
  unfold BitVec.packedTerOp
  simp only [dite_eq_right (by decide : ¬(64 = 0 ∨ (Ty.vec 2 f64).size < 64))]
  unfold BitVec.packedTerOp
  simp only [dite_eq_right (by decide : ¬(64 = 0 ∨ (Ty.vec 2 f64).size - 64 < 64))]
  unfold BitVec.packedTerOp
  simp only [dite_eq_right (by decide : ¬(64 = 0 ∨ (Ty.vec 2 f64).size - 64 - 64 < 64))]
  unfold BitVec.packedTerOp
  simp only [dite_eq_right (by decide : ¬(64 = 0 ∨ (Ty.vec 2 f64).size - 64 - 64 - 64 < 64))]
  unfold BitVec.packedTerOp
  simp only [dite_eq_left
    (by decide : (64 = 0 ∨ (Ty.vec 2 f64).size - 64 - 64 - 64 - 64 < 64))]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := toBits_v4f64_lanes c0 c1 c2 c3
  obtain ⟨ha0, ha1, ha2, ha3⟩ := toBits_v4f64_lanes a0 a1 a2 a3
  obtain ⟨hb0, hb1, hb2, hb3⟩ := toBits_v4f64_lanes b0 b1 b2 b3
  rw [hc0, hc1, hc2, hc3, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
  exact packedBinOp64_recombine (f c0 a0 b0) (f c1 a1 b1) (f c2 a2 b2) (f c3 a3 b3) _

private theorem vecHolds_f64_local {s : MachineData} {vr : RegMm} {v : BitVec 64}
    (h : (x64Mach.getVec s vr).setWidth 64 = v) :
    x64Mach.PDstHolds s f64 (.vec vr) v :=
  ⟨by decide, h⟩

private theorem stageF64_wp [Host] (tmp : RegMm) {pa : PArg Reg64 RegMm CondCode f64}
    {va : BitVec 64} {la : List Instr} {ra : RegMm} {s : MachineData}
    (hc : x64StageF64Ins tmp pa = some (la, ra))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hh : x64Mach.PArgHolds s f64 pa va) :
    ((ra ≠ .mm14 ∧ ra ≠ .mm15) ∨ ra = tmp) ∧
    @Program.wp _ (emitClean la)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 ra).setWidth 64 = va)
      (fun _ _ => False) s := by
  cases pa with
  | gpr _ => cases hc
  | vec vr =>
    simp only [x64StageF64Ins, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    have hvr := ne_of_not_mem_x64VecScratch (hpaV vr (by simp [pargVecs]))
    exact ⟨Or.inl hvr, Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, hh.2⟩⟩
  | imm ca =>
    simp only [x64StageF64Ins, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩; rcases hh with rfl
    refine ⟨Or.inr rfl, Program.wp.mono (x64Movi64_wp tmp ca s) ?_⟩
    rintro s' ⟨hd, hs, hg, hv, htmp⟩
    exact ⟨hd, hs, hg, hv, by rw [htmp, setWidth_512_128_64_local]⟩

private theorem vecHolds_v2f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 1 f64)}
    (h : (x64Mach.getVec s vr).setWidth 128 = toBits (Ty.vec 1 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 1 f64) (.vec vr) v :=
  ⟨by decide, h⟩

private theorem vecHolds_v4f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 2 f64)}
    (h : (x64Mach.getVec s vr).setWidth 256 = toBits (Ty.vec 2 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 2 f64) (.vec vr) v :=
  ⟨by decide, h⟩

private theorem ofLanes_256_64_splat (x : BitVec 64) :
    BitVec.ofLanes 256 64 (fun _ => x) = x64Splat256 x := by
  unfold BitVec.ofLanes
  simp only [show 256 / 64 = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [x64Splat256, BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, Bool.false_or, hi, decide_true, Bool.true_and, Nat.mul_zero,
    Nat.sub_zero, Nat.not_lt_zero, decide_false, Bool.not_false, Bool.or_assoc, Bool.or_comm]

private theorem x64Splat256_eq_toBits (m : BitVec 64) :
    x64Splat256 m = toBits (Ty.vec 2 f64) ((m, m), (m, m)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [x64Splat256, Ty.vec, toBits, Ty.size, Fmt.width, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_cast, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 64
  · simp [h1, show i < 128 by omega, show i < 192 by omega]
  · by_cases h2 : i < 128
    · simp [h1, h2, show i < 192 by omega, show i - 64 < 64 by omega,
        show i - 64 < 256 by omega, BitVec.getLsbD_of_ge m i (by omega)]
    · by_cases h3 : i < 192
      · simp [h1, h2, h3, show i - 64 < 256 by omega, show i - 128 < 256 by omega,
          show i - 128 < 64 by omega, BitVec.getLsbD_of_ge m i (by omega),
          BitVec.getLsbD_of_ge m (i - 64) (by omega)]
      · have heq : i - 192 = i - 128 - 64 := by omega
        simp [h1, h2, h3, show i - 64 < 256 by omega, show i - 128 < 256 by omega,
          heq, show i - 128 - 64 < 256 by omega, show i - 128 - 64 < 64 by omega,
          BitVec.getLsbD_of_ge m i (by omega), BitVec.getLsbD_of_ge m (i - 64) (by omega),
          BitVec.getLsbD_of_ge m (i - 128) (by omega)]
        intro _; omega

private theorem toBits_v4f64_xor_splat (a0 a1 a2 a3 m : BitVec 64) :
    toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) ^^^ x64Splat256 m =
      toBits (Ty.vec 2 f64) ((a0 ^^^ m, a1 ^^^ m), (a2 ^^^ m, a3 ^^^ m)) := by
  rw [x64Splat256_eq_toBits]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [Ty.vec, toBits, Ty.size, Fmt.width, BitVec.getLsbD_xor, BitVec.getLsbD_append,
    BitVec.getLsbD_cast]
  by_cases h1 : i < 128
  · simp only [h1, ↓reduceIte]; by_cases h2 : i < 64 <;> simp [h2]
  · simp only [h1, ↓reduceIte]; by_cases h2 : i - 128 < 64 <;> simp [h2]

private theorem toBits_v4f64_and_splat (a0 a1 a2 a3 m : BitVec 64) :
    toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) &&& x64Splat256 m =
      toBits (Ty.vec 2 f64) ((a0 &&& m, a1 &&& m), (a2 &&& m, a3 &&& m)) := by
  rw [x64Splat256_eq_toBits]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [Ty.vec, toBits, Ty.size, Fmt.width, BitVec.getLsbD_and, BitVec.getLsbD_append,
    BitVec.getLsbD_cast]
  by_cases h1 : i < 128
  · simp only [h1, ↓reduceIte]; by_cases h2 : i < 64 <;> simp [h2]
  · simp only [h1, ↓reduceIte]; by_cases h2 : i - 128 < 64 <;> simp [h2]

private theorem mapLanes64_allOnes256_shr1 :
    BitVec.mapLanes 64
      (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
        x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64)
      (BitVec.allOnes 256) = x64Splat256 0x7FFFFFFFFFFFFFFF#64 := by
  decide

private theorem mapLanes64_allOnes256_shl63 :
    BitVec.mapLanes 64
      (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
        x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64)
      (BitVec.allOnes 256) = x64Splat256 0x8000000000000000#64 := by
  decide

/-! ## 2. Named Single-Instruction `FallsTo` Helpers -/

private theorem vunpcklpd128_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vunpcklpd (.xmm vd) (.xmm r1) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (BitVec.packedBinOp 128
          (fun x y => ((y.extractLsb' 0 64) ++ (x.extractLsb' 0 64)).setWidth 128)
          (s.zmms.get (.xmm r1)) (s.zmms.get (.xmm r2)))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl

private theorem vunpckhpd128_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vunpckhpd (.xmm vd) (.xmm r1) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (BitVec.packedBinOp 128
          (fun x y => ((y.extractLsb' 64 64) ++ (x.extractLsb' 64 64)).setWidth 128)
          (s.zmms.get (.xmm r1)) (s.zmms.get (.xmm r2)))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl

private theorem vmovups128_reg_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovups (.avx (.xmm vd)) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms :=
        (s.zmms.set (.xmm vd) ((s.zmms.get512 vs).setWidth 128)) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; exact hk _ rfl

private theorem vmovups256_reg_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vmovups (.avx (.ymm vd)) (.avx (.ymm vs)))) s
      (fun s' => s' = { s with zmms :=
        (s.zmms.set (.ymm vd) ((s.zmms.get512 vs).setWidth 256)) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; exact hk _ rfl

private theorem vbroadcastsd_reg_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vbroadcastsd (.ymm vd) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (BitVec.ofLanes 256 64 (fun _ => (s.zmms.get (.xmm vs)).take 64))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg]; exact hk _ rfl

private theorem vinsertf128_1_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo
      (x64Avx .w256 (.vinsertf128 (.ymm vd) (.ymm r1) (.avx (.xmm r2)) (.int64 1))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        ((((s.zmms.get (.xmm r2)).setWidth 256) <<< 128) |||
          ((s.zmms.get (.ymm r1)).extractLsb' 0 128).setWidth 256)) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg, ConstExpr.interp!]
  have hb : (Int64.toBitVec 1).getLsbD 0 = true := by decide
  simp only [hb, ↓reduceIte]; exact hk _ rfl

private theorem vextractf128_1_fallsTo (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo
      (x64Avx .w256 (.vextractf128 (.avx (.xmm vd)) (.ymm vs) (.int64 1))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        ((s.zmms.get (.ymm vs)).extractLsb' 128 128)) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, MachineData.setAvx, MachineData.setAvxReg, ConstExpr.interp!]
  have hb : (Int64.toBitVec 1).getLsbD 0 = true := by decide
  simp only [hb, ↓reduceIte]; exact hk _ rfl

private theorem vpcmpeqd256_self_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpcmpeqd (.ymm vd) (.ymm vd) (.avx (.ymm vd)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd) (BitVec.allOnes 256)) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  rw [packedBinOp32_cmpeq_self (k := 8)]; exact hk _ rfl

private theorem vpsrlq256_1_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpsrlq (.ymm vd) (.ymm vd) (.int64 1))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        ((s.zmms.get (.ymm vd)).mapLanes 64
          (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
            x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, MachineData.setAvxReg, ConstExpr.interp!]; exact hk _ rfl

private theorem vpsllq256_63_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpsllq (.ymm vd) (.ymm vd) (.int64 63))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        ((s.zmms.get (.ymm vd)).mapLanes 64
          (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
            x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, MachineData.setAvxReg, ConstExpr.interp!]; exact hk _ rfl

private theorem vpand256_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpand (.ymm vd) (.ymm r1) (.avx (.ymm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (s.zmms.get (.ymm r1) &&& s.zmms.get (.ymm r2))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl

private theorem vpxor256_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vpxor (.ymm vd) (.ymm r1) (.avx (.ymm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (s.zmms.get (.ymm r1) ^^^ s.zmms.get (.ymm r2))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl

private theorem vpand128_reg_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpand (.xmm vd) (.xmm r1) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (s.zmms.get (.xmm r1) &&& s.zmms.get (.xmm r2))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl

private theorem vpxor128_reg_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpxor (.xmm vd) (.xmm r1) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (s.zmms.get (.xmm r1) ^^^ s.zmms.get (.xmm r2))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]; exact hk _ rfl

private theorem vfmadd231pd_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vfmadd231pd (.ymm vd) (.ymm r1) (.avx (.ymm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (BitVec.packedTerOp 64 sseFma231_64 ((s.zmms.get512 vd).setWidth 256)
          ((s.zmms.get512 r1).setWidth 256) ((s.zmms.get512 r2).setWidth 256))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
  exact hk _ rfl

/-! ## 3. Staging Helpers (`x64Movi128Vex_wp`, `x64StageV4F64_wp`, `x64StageV2F64Pair_wp`) -/

private theorem x64Movi128Vex_wp [Host] (vd tmp : RegMm) (hne : tmp ≠ vd) (lo hi : BitVec 64)
    (s : MachineData) :
    @Program.wp _ (emitClean (x64Movi128VexIns vd tmp lo hi))
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 128 = toBits (Ty.vec 1 f64) (lo, hi))
      (fun _ _ => False) s := by
  dsimp only [x64Movi128VexIns]
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append (x64Movi64_wp vd lo s) ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hvd1⟩
  refine Program.wp.append (x64Movi64_wp tmp hi s1) ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, htmp2⟩
  refine Program.wp.mono (Directive.FallsTo.wp (vunpcklpd128_fallsTo vd vd tmp s2)) ?_
  rintro s' rfl
  refine ⟨hd2.trans hd1, hs2.trans hs1, fun r hr => (hg2 r hr).trans (hg1 r hr),
    fun vr h1 h2 => by rw [RegZmms.get512_set_xmm_of_ne _ h1.symm, hv2 vr h2, hv1 vr h1], ?_⟩
  rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512),
    BitVec.setWidth_eq]
  simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
  rw [hv2 vd hne.symm, hvd1, htmp2]
  unfold BitVec.packedBinOp BitVec.ofLanes BitVec.lane
  simp only [show (128 : Nat) / 128 = 1 from rfl, List.range, List.range.loop,
    List.foldl_cons, List.foldl_nil, Nat.mul_zero]
  bv_bit_grind [Ty.vec, toBits]

public theorem x64VmoviWith_w256_only_vd [Host] {vd : RegMm} {c : BitVec 512} {ci : List Instr}
    (hv : x64VmoviWithIns .mm14 .w256 vd c = some ci) (s : MachineData) :
    @Program.wp _ (emitClean ci)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 256 = c.setWidth 256)
      (fun _ _ => False) s := by
  dsimp only [x64VmoviWithIns] at hv
  split at hv
  · rename_i hz; simp only [Option.some.injEq] at hv; subst hv
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (vpxor256_fallsTo vd vd vd s)) ?_
    rintro s' rfl
    refine ⟨rfl, rfl, fun _ _ => rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _, ?_⟩
    rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, BitVec.xor_self, beq_iff_eq.mp hz]
  · split at hv
    · rename_i hones; simp only [Option.some.injEq] at hv; subst hv
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (vpcmpeqd256_self_fallsTo vd s)) ?_
      rintro s' rfl
      refine ⟨rfl, rfl, fun _ _ => rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _, ?_⟩
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq, beq_iff_eq.mp hones]
    · split at hv
      · rename_i habs; simp only [Option.some.injEq] at hv; subst hv
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (vpcmpeqd256_self_fallsTo vd s)) ?_
        rintro s1 rfl
        refine Program.wp.mono (Directive.FallsTo.wp (vpsrlq256_1_fallsTo vd _)) ?_
        rintro s' rfl
        refine ⟨rfl, rfl, fun _ _ => rfl, fun vr hvr => by
          rw [RegZmms.get512_set_ymm_of_ne _ hvr.symm, RegZmms.get512_set_ymm_of_ne _ hvr.symm], ?_⟩
        rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
          BitVec.setWidth_eq]
        simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
        rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
          BitVec.setWidth_eq, beq_iff_eq.mp habs]
        exact mapLanes64_allOnes256_shr1
      · split at hv
        · rename_i hneg; simp only [Option.some.injEq] at hv; subst hv
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (vpcmpeqd256_self_fallsTo vd s)) ?_
          rintro s1 rfl
          refine Program.wp.mono (Directive.FallsTo.wp (vpsllq256_63_fallsTo vd _)) ?_
          rintro s' rfl
          refine ⟨rfl, rfl, fun _ _ => rfl, fun vr hvr => by
            rw [RegZmms.get512_set_ymm_of_ne _ hvr.symm,
              RegZmms.get512_set_ymm_of_ne _ hvr.symm], ?_⟩
          rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
            BitVec.setWidth_eq]
          simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
          rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
            BitVec.setWidth_eq, beq_iff_eq.mp hneg]
          exact mapLanes64_allOnes256_shl63
        · split at hv
          · rename_i hsp; simp only [Option.some.injEq] at hv; subst hv
            let lane0 := (c.setWidth 256).extractLsb' 0 64
            have hsplat : c.setWidth 256 = x64Splat256 lane0 := beq_iff_eq.mp hsp
            simp only [emitClean_append, emitClean_cons, emitClean_nil]
            refine Program.wp.append (x64Movi64_wp vd lane0 s) ?_
            rintro s1 ⟨hd1, hs1, hg1, hv1, hvd1⟩
            refine Program.wp.mono (Directive.FallsTo.wp (vbroadcastsd_reg_fallsTo vd vd s1)) ?_
            rintro s' rfl
            refine ⟨hd1, hs1, hg1, fun vr hvr => by
              rw [RegZmms.get512_set_ymm_of_ne _ hvr.symm, hv1 vr hvr], ?_⟩
            rw [RegZmms.get512_set_ymm_same,
              BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
              BitVec.setWidth_eq, RegZmms.get_eq_setWidth, take_eq_setWidth,
              BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
            dsimp only [AvxReg.base]
            rw [hvd1, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
              BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq, hsplat]
            exact ofLanes_256_64_splat lane0
          · cases hv

public theorem x64StageV4F64_wp [Host] (tmp : RegMm)
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)}
    {va : Val (Ty.vec 2 f64)} {la : List Instr} {ra : RegMm} {s : MachineData}
    (hst : x64StageV4F64Ins tmp pa = some (la, ra))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 2 f64) pa va) :
    ((ra ∉ x64VecScratch) ∨ ra = tmp) ∧
    @Program.wp _ (emitClean la)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 ra).setWidth 256 = toBits (Ty.vec 2 f64) va)
      (fun _ _ => False) s := by
  cases pa with
  | vec vr =>
    dsimp only [x64StageV4F64Ins] at hst; simp only [Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    refine ⟨Or.inl (hpaV vr (by simp [pargVecs])), ?_⟩
    simp only [emitClean_nil]
    exact Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, hha.2⟩
  | imm ca =>
    dsimp only [x64StageV4F64Ins] at hst
    cases hv : x64VmoviWithIns .mm14 .w256 tmp ((toBits (Ty.vec 2 f64) ca).setWidth 512) with
    | none => rw [hv] at hst; cases hst
    | some ci =>
      rw [hv] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      rcases hst with ⟨rfl, rfl⟩; rcases hha with rfl
      refine ⟨Or.inr rfl, Program.wp.mono (x64VmoviWith_w256_only_vd hv s) ?_⟩
      rintro s' ⟨hd, hs, hg, hv', hvd⟩
      exact ⟨hd, hs, hg, hv', by
        rw [hvd, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512)]
        exact BitVec.setWidth_eq (toBits (Ty.vec 2 f64) ca)⟩
  | gpr _ => dsimp only [x64StageV4F64Ins] at hst; cases hst

/-! ## 4. VEX256 `v4f64` Arithmetic (`vaddpd`/`vsubpd`/`vmulpd`/`vfmadd231pd`) & `fabs`/`fneg` -/

public theorem x64EmitV4F64Bin_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (mk : RegMm → RegMm → RegMm → Instr)
    (sem : BitVec 64 → BitVec 64 → BitVec 64)
    (hstep : ∀ d s1 s2 st, Directive.FallsTo (.instr (mk d s1 s2)) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
        (BitVec.packedBinOp 64 sem ((st.zmms.get512 s1).setWidth 256)
          ((st.zmms.get512 s2).setWidth 256))) }))
    (hbridge : P (((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)), ()))
    (hc : x64EmitV4F64BinIns vd pa pb mk = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64, Ty.vec 2 f64])
      (pa, pb, ()) (((a0, a1), (a2, a3)), ((b0, b1), (b2, b3)), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV4F64BinIns] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨hra, hwa⟩ := x64StageV4F64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 2 f64) pb ((b0, b1), (b2, b3)) := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr (by simp [pargVecs])))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := x64StageV4F64_wp .mm15 hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.append hwb ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
  refine Program.wp.mono (Directive.FallsTo.wp (hstep vd ra rb s2)) ?_
  rintro s' rfl
  have hne15 : ra ≠ .mm15 := by
    rcases hra with hns | rfl
    · exact (ne_of_not_mem_x64VecScratch hns).2
    · decide
  refine ⟨⟨⟨(((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)), ()),
    hbridge, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, hd2.trans hd1⟩, ?_⟩
  · dsimp only [x64Mach]
    rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, hv2 ra hne15, hra1, hrb2]
    exact packedBinOp64_v4f64 sem a0 a1 a2 a3 b0 b1 b2 b3
  · refine vecFrame_upd
      (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
        (hg1 r (ne_of_not_mem_x64Scratch hr).1))
      (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hvr
        dsimp only
        rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1), hv2 vr hvr.2.2, hv1 vr hvr.2.1])
      (Or.inr (hs2.trans hs1))

public theorem x64EmitV4F64Fma_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {va vb vc : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV4F64FmaIns vd pa pb pc = some (c, clob))
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, pc, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64])
      (pa, pb, pc, ()) (va, vb, vc, ()))
    (hwp : (OpCode.ffma (Ty.vec 2 f64)).wp (va, vb, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  have hP : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : BitVec 64),
      (OpCode.ffma (Ty.vec 2 f64)).wp
        (((a0, a1), (a2, a3)), ((b0, b1), (b2, b3)), ((c0, c1), (c2, c3)), ()) P →
      P (((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
          (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)), ()) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 hw
    dsimp only [OpCode.wp, liftFloatRel3, Fmt.format] at hw
    have h0 := sseFma231_64_wp a0 b0 c0 _ hw
    have h1 := sseFma231_64_wp a1 b1 c1 _ h0
    have h2 := sseFma231_64_wp a2 b2 c2 _ h1
    exact sseFma231_64_wp a3 b3 c3 _ h2
  dsimp only [x64EmitV4F64FmaIns] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra0⟩; rcases prb with ⟨lb, rb0⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _ | ⟨hhc, _⟩⟩⟩
  have hneVd := ne_of_not_mem_x64VecScratch hdV
  have ⟨hra0, hwa⟩ := x64StageV4F64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_3_1 pa pb pc vr hr)) hha
  have hne15 : ra0 ≠ .mm15 := by
    rcases hra0 with hns | rfl; exact (ne_of_not_mem_x64VecScratch hns).2; decide
  have hstageAB : @Program.wp h (emitClean (la ++ lb))
      (fun s2 => s2.dmem = s.dmem ∧ s2.status = s.status ∧
        (∀ r, r ≠ .r10 → s2.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ .mm14 → vr ≠ .mm15 → s2.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s2.zmms.get512 ra0).setWidth 256 = toBits (Ty.vec 2 f64) va ∧
        (s2.zmms.get512 rb0).setWidth 256 = toBits (Ty.vec 2 f64) vb)
      (fun _ _ => False) s := by
    rw [emitClean_append]
    refine Program.wp.append hwa ?_
    rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
    have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 2 f64) pb vb := by
      cases pb with
      | vec vr =>
        have hvr := ne_of_not_mem_x64VecScratch
          (hpaV vr (pargVecs_sub_3_2 pa (.vec vr) pc vr (by simp [pargVecs])))
        exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
      | imm _ => exact hhb
      | gpr _ => cases hhb
    have ⟨_, hwb⟩ := x64StageV4F64_wp .mm15 hlb
      (fun vr hr => hpaV vr (pargVecs_sub_3_2 pa pb pc vr hr)) hhb1
    refine Program.wp.mono hwb ?_
    rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
    exact ⟨hd2.trans hd1, hs2.trans hs1, fun r hr => (hg2 r hr).trans (hg1 r hr),
      fun vr h14 h15 => (hv2 vr h15).trans (hv1 vr h14), by rw [hv2 ra0 hne15, hra1], hrb2⟩
  rcases va with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases vb with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rcases vc with ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩
  have hP0 := hP a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 hwp
  have hrb14_of_ne : rb0 ≠ .mm14 := by
    cases pb with
    | vec vr =>
      dsimp only [x64StageV4F64Ins] at hlb; simp only [Option.some.injEq, Prod.mk.injEq] at hlb
      rcases hlb with ⟨_, rfl⟩
      exact (ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_3_2 pa (.vec vr) pc vr (by simp [pargVecs])))).1
    | imm cb =>
      dsimp only [x64StageV4F64Ins] at hlb
      cases hv : x64VmoviWithIns .mm14 .w256 .mm15 _ with
      | none => rw [hv] at hlb; cases hlb
      | some _ =>
        rw [hv] at hlb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlb
        rw [← hlb.2]; decide
    | gpr _ => dsimp only [x64StageV4F64Ins] at hlb; cases hlb
  cases pc with
  | gpr _ => cases hc
  | vec rvc =>
    have hrvc := ne_of_not_mem_x64VecScratch
      (hpaV rvc (pargVecs_sub_3_3 pa pb (.vec rvc) rvc (by simp [pargVecs])))
    by_cases hcv : rvc = vd
    · subst hcv
      simp only [regMm_beq_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp
      simp only [emitClean_append, emitClean_cons, emitClean_nil]
      refine Program.wp.append (by simpa [emitClean_append] using hstageAB) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      refine Program.wp.mono (Directive.FallsTo.wp (vfmadd231pd_fallsTo rvc ra0 rb0 s2)) ?_
      rintro s' rfl
      refine ⟨⟨⟨_, hP0, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, hd2⟩,
        vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            dsimp only
            rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1), hv2 vr hvr.2.1 hvr.2.2])
          (Or.inr hs2)⟩
      have hhc2 :
          (s.zmms.get512 rvc).setWidth 256 = toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)) := hhc.2
      dsimp only [x64Mach]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq, hv2 rvc hneVd.1 hneVd.2, hhc2, hra2, hrb2]
      exact packedTerOp64_v4f64 sseFma231_64 c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3
    · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp
      simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
      rw [← List.append_assoc (emitClean la) (emitClean lb)]
      refine Program.wp.append (by simpa [emitClean_append] using hstageAB) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      let paSave := if ra0 == vd then
        ([x64AvxI .w256 (.vmovups (.avx (.ymm .mm14)) (.avx (.ymm vd)))], RegMm.mm14) else ([], ra0)
      let pbSave := if rb0 == vd then
        ([x64AvxI .w256 (.vmovups (.avx (.ymm .mm15)) (.avx (.ymm vd)))], RegMm.mm15) else ([], rb0)
      let sa := paSave.1; let ra := paSave.2; let sb := pbSave.1; let rb := pbSave.2
      have hsaveA : @Program.wp h (emitClean sa)
          (fun s3 => s3.dmem = s2.dmem ∧ s3.status = s2.status ∧ s3.regs = s2.regs ∧
            (∀ vr, vr ≠ .mm14 → s3.zmms.get512 vr = s2.zmms.get512 vr) ∧
            (s3.zmms.get512 ra).setWidth 256 = toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) ∧
            ra ≠ vd ∧ ra ≠ .mm15) (fun _ _ => False) s2 := by
        dsimp only [sa, ra, paSave]; by_cases h1 : ra0 = vd
        · subst h1; simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo .mm14 ra0 s2)) ?_
          rintro s3 rfl
          refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
            ?_, hneVd.1.symm, by decide⟩
          rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
            BitVec.setWidth_eq, hra2]
        · simp only [regMm_beq_false h1, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
          exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, hra2, h1, hne15⟩
      refine Program.wp.append hsaveA ?_
      rintro s3 ⟨hd3, hs3, hg3, hv3, hra3, hrane, hra15⟩
      have hsaveB : @Program.wp h (emitClean sb)
          (fun s4 => s4.dmem = s3.dmem ∧ s4.status = s3.status ∧ s4.regs = s3.regs ∧
            (∀ vr, vr ≠ .mm15 → s4.zmms.get512 vr = s3.zmms.get512 vr) ∧
            (s4.zmms.get512 rb).setWidth 256 = toBits (Ty.vec 2 f64) ((b0, b1), (b2, b3)) ∧
            rb ≠ vd) (fun _ _ => False) s3 := by
        dsimp only [sb, rb, pbSave]; by_cases h1 : rb0 = vd
        · subst h1; simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo .mm15 rb0 s3)) ?_
          rintro s4 rfl
          refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
            ?_, hneVd.2.symm⟩
          rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
            BitVec.setWidth_eq, hv3 rb0 hneVd.1, hrb2]
        · simp only [regMm_beq_false h1, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
          exact Program.wp_nil
            ⟨rfl, rfl, rfl, fun _ _ => rfl, by rw [hv3 rb0 hrb14_of_ne, hrb2], h1⟩
      refine Program.wp.append hsaveB ?_
      rintro s4 ⟨hd4, hs4, hg4, hv4, hrb4, hrbne⟩
      refine Program.wp.cons (Directive.FallsTo.wp (vmovups256_reg_fallsTo vd rvc s4)) ?_
      rintro s5 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (vfmadd231pd_fallsTo vd ra rb _)) ?_
      rintro s' rfl
      refine ⟨⟨⟨_, hP0, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩,
        hd4.trans (hd3.trans hd2)⟩,
        vecFrame_upd (fun r hr => by rw [hg4, hg3]; exact hg2 r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            dsimp only
            rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
              RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
              hv4 vr hvr.2.2, hv3 vr hvr.2.1, hv2 vr hvr.2.1 hvr.2.2])
          (Or.inr (hs4.trans (hs3.trans hs2)))⟩
      have hhc2 :
          (s.zmms.get512 rvc).setWidth 256 = toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)) := hhc.2
      dsimp only [x64Mach]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq, RegZmms.get512_set_ymm_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
        RegZmms.get512_set_ymm_of_ne _ hrane.symm, RegZmms.get512_set_ymm_of_ne _ hrbne.symm,
        hv4 rvc hrvc.2, hv3 rvc hrvc.1, hv2 rvc hrvc.1 hrvc.2, hhc2,
        hv4 ra hra15, hra3, hrb4]
      exact packedTerOp64_v4f64 sseFma231_64 c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3
  | imm cc =>
    rcases hhc with rfl
    peel1 hc => lc hlc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    apply vecFallsTo_of_wp
    simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
    rw [← List.append_assoc (emitClean la) (emitClean lb)]
    refine Program.wp.append (by simpa [emitClean_append] using hstageAB) ?_
    rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
    let paSave := if ra0 == vd then
      ([x64AvxI .w256 (.vmovups (.avx (.ymm .mm14)) (.avx (.ymm vd)))], RegMm.mm14) else ([], ra0)
    let pbSave := if rb0 == vd then
      ([x64AvxI .w256 (.vmovups (.avx (.ymm .mm15)) (.avx (.ymm vd)))], RegMm.mm15) else ([], rb0)
    let sa := paSave.1; let ra := paSave.2; let sb := pbSave.1; let rb := pbSave.2
    have hsaveA : @Program.wp h (emitClean sa)
        (fun s3 => s3.dmem = s2.dmem ∧ s3.status = s2.status ∧ s3.regs = s2.regs ∧
          (∀ vr, vr ≠ .mm14 → s3.zmms.get512 vr = s2.zmms.get512 vr) ∧
          (s3.zmms.get512 ra).setWidth 256 = toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) ∧
          ra ≠ vd ∧ ra ≠ .mm15) (fun _ _ => False) s2 := by
      dsimp only [sa, ra, paSave]; by_cases h1 : ra0 = vd
      · subst h1; simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo .mm14 ra0 s2)) ?_
        rintro s3 rfl
        refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
          ?_, hneVd.1.symm, by decide⟩
        rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
          BitVec.setWidth_eq, hra2]
      · simp only [regMm_beq_false h1, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
        exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, hra2, h1, hne15⟩
    refine Program.wp.append hsaveA ?_
    rintro s3 ⟨hd3, hs3, hg3, hv3, hra3, hrane, hra15⟩
    have hsaveB : @Program.wp h (emitClean sb)
        (fun s4 => s4.dmem = s3.dmem ∧ s4.status = s3.status ∧ s4.regs = s3.regs ∧
          (∀ vr, vr ≠ .mm15 → s4.zmms.get512 vr = s3.zmms.get512 vr) ∧
          (s4.zmms.get512 rb).setWidth 256 = toBits (Ty.vec 2 f64) ((b0, b1), (b2, b3)) ∧
          rb ≠ vd) (fun _ _ => False) s3 := by
      dsimp only [sb, rb, pbSave]; by_cases h1 : rb0 = vd
      · subst h1; simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo .mm15 rb0 s3)) ?_
        rintro s4 rfl
        refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
          ?_, hneVd.2.symm⟩
        rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
          BitVec.setWidth_eq, hv3 rb0 hneVd.1, hrb2]
      · simp only [regMm_beq_false h1, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
        exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, by rw [hv3 rb0 hrb14_of_ne, hrb2], h1⟩
    refine Program.wp.append hsaveB ?_
    rintro s4 ⟨hd4, hs4, hg4, hv4, hrb4, hrbne⟩
    refine Program.wp.append (x64VmoviWith_w256_only_vd hlc s4) ?_
    rintro s5 ⟨hd5, hs5, hg5, hv5, hvd5⟩
    refine Program.wp.mono (Directive.FallsTo.wp (vfmadd231pd_fallsTo vd ra rb s5)) ?_
    rintro s' rfl
    refine ⟨⟨⟨_, hP0, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩,
      hd5.trans (hd4.trans (hd3.trans hd2))⟩,
      vecFrame_upd (fun r hr => by
          rw [hg5 r (ne_of_not_mem_x64Scratch hr).1, hg4, hg3]
          exact hg2 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
            hv5 vr hvr.1, hv4 vr hvr.2.2, hv3 vr hvr.2.1, hv2 vr hvr.2.1 hvr.2.2])
        (Or.inr (hs5.trans (hs4.trans (hs3.trans hs2))))⟩
    dsimp only [x64Mach]
    have hc256 : BitVec.setWidth 256 (toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3))) =
        toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)) := BitVec.setWidth_eq _
    rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, hvd5, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      hc256, hv5 ra hrane, hv4 ra hra15, hra3, hv5 rb hrbne, hrb4]
    exact packedTerOp64_v4f64 sseFma231_64 c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3

public theorem x64EmitV4F64BitUnary_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {isAbs : Bool}
    {c : List Instr} {clob : FlagMask}
    {va : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV4F64BitUnaryIns vd pa isAbs = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64]) (pa, ()) (va, ()))
    (hwp : (if isAbs then (OpCode.fabs (Ty.vec 2 f64)).wp (va, ()) P
            else (OpCode.fneg (Ty.vec 2 f64)).wp (va, ()) P)) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV4F64BitUnaryIns] at hc
  peel1 hc => pr hla; rcases pr with ⟨la, ra⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _⟩
  have ⟨hra, hwa⟩ := x64StageV4F64_wp .mm14 hla
    (fun vr hr => hpaV vr (by cases pa <;> simp [tupArgVecs, pargVecs] at hr ⊢ <;> exact hr)) hha
  have hne15 : ra ≠ .mm15 := by
    rcases hra with hns | rfl; exact (ne_of_not_mem_x64VecScratch hns).2; decide
  rcases va with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  apply vecFallsTo_of_wp
  rw [emitClean_append]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  cases isAbs
  · simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil] at hwp ⊢
    refine Program.wp.cons (Directive.FallsTo.wp (vpcmpeqd256_self_fallsTo .mm15 s1)) ?_
    rintro s2 rfl
    refine Program.wp.cons (Directive.FallsTo.wp (vpsllq256_63_fallsTo .mm15 _)) ?_
    rintro s3 rfl
    refine Program.wp.mono (Directive.FallsTo.wp (vpxor256_fallsTo vd ra .mm15 _)) ?_
    rintro s' rfl
    refine ⟨⟨⟨(((a0 ^^^ (1#64 <<< 63), a1 ^^^ (1#64 <<< 63)),
               (a2 ^^^ (1#64 <<< 63), a3 ^^^ (1#64 <<< 63))), ()),
      hwp, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, hd1⟩, ?_⟩
    · dsimp only [x64Mach]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq]
      simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_ymm_of_ne _ hne15.symm,
        RegZmms.get512_set_ymm_of_ne _ hne15.symm, hra1,
        RegZmms.get512_set_ymm_same, RegZmms.get512_set_ymm_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
        BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
        mapLanes64_allOnes256_shl63]
      exact toBits_v4f64_xor_splat a0 a1 a2 a3 0x8000000000000000#64
    · refine vecFrame_upd
        (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.2),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.2), hv1 vr hvr.2.1])
        (Or.inr hs1)
  · simp only [↓reduceIte, emitClean_cons, emitClean_nil] at hwp ⊢
    refine Program.wp.cons (Directive.FallsTo.wp (vpcmpeqd256_self_fallsTo .mm15 s1)) ?_
    rintro s2 rfl
    refine Program.wp.cons (Directive.FallsTo.wp (vpsrlq256_1_fallsTo .mm15 _)) ?_
    rintro s3 rfl
    refine Program.wp.mono (Directive.FallsTo.wp (vpand256_fallsTo vd ra .mm15 _)) ?_
    rintro s' rfl
    refine ⟨⟨⟨(((a0 &&& ~~~(1#64 <<< 63), a1 &&& ~~~(1#64 <<< 63)),
               (a2 &&& ~~~(1#64 <<< 63), a3 &&& ~~~(1#64 <<< 63))), ()),
      hwp, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, hd1⟩, ?_⟩
    · dsimp only [x64Mach]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq]
      simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_ymm_of_ne _ hne15.symm,
        RegZmms.get512_set_ymm_of_ne _ hne15.symm, hra1,
        RegZmms.get512_set_ymm_same, RegZmms.get512_set_ymm_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
        BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
        mapLanes64_allOnes256_shr1]
      exact toBits_v4f64_and_splat a0 a1 a2 a3 0x7FFFFFFFFFFFFFFF#64
    · refine vecFrame_upd
        (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.2),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.2), hv1 vr hvr.2.1])
        (Or.inr hs1)

/-! ## 5. Pure-VEX Bitwise `.and` / `.xor` on `f64`, `v2f64`, `v4f64` -/

private theorem x64EmitF64BitBin_core {h : Host} {k : Nat} {vd : RegMm} (isAnd : Bool)
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BinIns vd pa pb (fun d s1 s2 =>
      if isAnd then x64Avx128I (.vpand (.xmm d) (.xmm s1) (.avx (.xmm s2)))
      else x64Avx128I (.vpxor (.xmm d) (.xmm s1) (.avx (.xmm s2)))) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : P (if isAnd then va &&& vb else va ^^^ vb, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitF64BinIns] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨hra, hwa⟩ := stageF64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  have hne15 : ra ≠ .mm15 := by rcases hra with ⟨_, h2⟩ | rfl; exact h2; decide
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr (by simp [pargVecs])))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := stageF64_wp .mm15 hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.append hwb ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwp ⊢
    refine Program.wp.mono (Directive.FallsTo.wp (vpxor128_reg_fallsTo vd ra rb s2)) ?_
    rintro s' rfl
    refine ⟨⟨⟨(va ^^^ vb, ()), hwp, .cons (vecHolds_f64_local ?_) .nil⟩, hd2.trans hd1⟩,
      vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
          (hg1 r (ne_of_not_mem_x64Scratch hr).1))
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
            hv2 vr hvr.2.2, hv1 vr hvr.2.1])
        (Or.inr (hs2.trans hs1))⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      BitVec.setWidth_xor]
    simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), hv2 ra hne15, hra1, hrb2]
  · simp only [↓reduceIte] at hwp ⊢
    refine Program.wp.mono (Directive.FallsTo.wp (vpand128_reg_fallsTo vd ra rb s2)) ?_
    rintro s' rfl
    refine ⟨⟨⟨(va &&& vb, ()), hwp, .cons (vecHolds_f64_local ?_) .nil⟩, hd2.trans hd1⟩,
      vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
          (hg1 r (ne_of_not_mem_x64Scratch hr).1))
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
            hv2 vr hvr.2.2, hv1 vr hvr.2.1])
        (Or.inr (hs2.trans hs1))⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      BitVec.setWidth_and]
    simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), hv2 ra hne15, hra1, hrb2]

private def stageV2F64Arg (tmp helper : RegMm) :
    PArg Reg64 RegMm CondCode (Ty.vec 1 f64) → Option (List Instr × RegMm)
  | .vec vr => some ([], vr)
  | .imm c => some (x64Movi128VexIns tmp helper c.1 c.2, tmp)
  | _ => none

private theorem x64StageV2F64Pair_wp [Host] {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)}
    {la lb : List Instr} {ra rb : RegMm}
    {a0 a1 b0 b1 : BitVec 64} {s : MachineData}
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 1 f64, Ty.vec 1 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 1 f64) pa (a0, a1))
    (hhb : x64Mach.PArgHolds s (Ty.vec 1 f64) pb (b0, b1))
    (hla : stageV2F64Arg .mm14 .mm15 pa = some (la, ra))
    (hlb : stageV2F64Arg .mm15 vd pb = some (lb, rb)) :
    let (la', ra') := if rb == .mm15 && ra == vd then
      (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], .mm14)
                else (la, ra)
    @Program.wp _ (emitClean (la' ++ lb))
      (fun s2 => s2.dmem = s.dmem ∧ s2.status = s.status ∧
        (∀ r, r ≠ .r10 → s2.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ vd → vr ≠ .mm14 → vr ≠ .mm15 → s2.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s2.zmms.get512 ra').setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1) ∧
        (s2.zmms.get512 rb).setWidth 128 = toBits (Ty.vec 1 f64) (b0, b1))
      (fun _ _ => False) s := by
  have hneVd := ne_of_not_mem_x64VecScratch hdV
  dsimp only [stageV2F64Arg] at hla hlb
  cases pa with
  | gpr _ => cases hla
  | vec rva =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hla; rcases hla with ⟨rfl, rfl⟩
    have hrva := ne_of_not_mem_x64VecScratch
      (hpaV rva (pargVecs_sub_2_1 (.vec rva) pb rva (by simp [pargVecs])))
    cases pb with
    | gpr _ => cases hlb
    | vec rvb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hlb; rcases hlb with ⟨rfl, rfl⟩
      have hrvb := ne_of_not_mem_x64VecScratch
        (hpaV rvb (pargVecs_sub_2_2 (.vec rva) (.vec rvb) rvb (by simp [pargVecs])))
      simp only [regMm_beq_false hrvb.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, emitClean_nil]
      exact Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, hha.2, hhb.2⟩
    | imm cb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hlb; rcases hlb with ⟨rfl, rfl⟩
      rcases hhb with rfl
      by_cases hav : rva = vd
      · subst hav
        simp only [regMm_beq_self, Bool.and_self, ↓reduceIte, List.nil_append,
          emitClean_append, emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (vmovups128_reg_fallsTo .mm14 rva s)) ?_
        rintro s1 rfl
        refine Program.wp.mono (x64Movi128Vex_wp .mm15 rva hneVd.2 b0 b1 _) ?_
        rintro s2 ⟨hd2, hs2, hg2, hv2, h15⟩
        refine ⟨hd2, hs2, hg2, fun vr h1 h2 h3 => by
          rw [hv2 vr h3 h1, RegZmms.get512_set_xmm_of_ne _ h2.symm], ?_, h15⟩
        have hha2 : (s.zmms.get512 rva).setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1) := hha.2
        rw [hv2 .mm14 (by decide) hneVd.1.symm, RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq, hha2]
      · simp only [regMm_beq_self, regMm_beq_false hav, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, List.nil_append]
        refine Program.wp.mono (x64Movi128Vex_wp .mm15 vd hneVd.2 b0 b1 s) ?_
        rintro s2 ⟨hd2, hs2, hg2, hv2, h15⟩
        exact ⟨hd2, hs2, hg2, fun vr h1 _ h3 => hv2 vr h3 h1,
          by rw [hv2 rva hrva.2 hav]; exact hha.2, h15⟩
  | imm ca =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hla; rcases hla with ⟨rfl, rfl⟩
    rcases hha with rfl
    cases pb with
    | gpr _ => cases hlb
    | vec rvb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hlb; rcases hlb with ⟨rfl, rfl⟩
      have hrvb := ne_of_not_mem_x64VecScratch (hpaV rvb (by simp [tupArgVecs]))
      simp only [regMm_beq_false hrvb.2, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
      refine Program.wp.mono (x64Movi128Vex_wp .mm14 .mm15 (by decide) a0 a1 s) ?_
      rintro s1 ⟨hd1, hs1, hg1, hv1, h14⟩
      exact ⟨hd1, hs1, hg1, fun vr _ h2 h3 => hv1 vr h2 h3, h14,
        by rw [hv1 rvb hrvb.1 hrvb.2]; exact hhb.2⟩
    | imm cb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hlb; rcases hlb with ⟨rfl, rfl⟩
      rcases hhb with rfl
      simp only [regMm_beq_self, regMm_beq_false hneVd.1.symm, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, emitClean_append]
      refine Program.wp.append (x64Movi128Vex_wp .mm14 .mm15 (by decide) a0 a1 s) ?_
      rintro s1 ⟨hd1, hs1, hg1, hv1, h14⟩
      refine Program.wp.mono (x64Movi128Vex_wp .mm15 vd hneVd.2 b0 b1 s1) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, h15⟩
      exact ⟨hd2.trans hd1, hs2.trans hs1, fun r hr => (hg2 r hr).trans (hg1 r hr),
        fun vr h1 h2 h3 => by rw [hv2 vr h3 h1, hv1 vr h2 h3],
        by rw [hv2 .mm14 (by decide) hneVd.1.symm, h14], h15⟩

public theorem x64EmitF64VecBitBin_spec {h : Host} {k : Nat} {t : Ty} (isAnd : Bool)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64VecBitBinIns isAnd pas dsts = some (c, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (if isAnd then (OpCode.and t).wp vs P else (OpCode.xor t).wp vs P))
    (ht3 : t ≠ Ty.vec 3 f64) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) (tupDstGprs dsts ++ x64Scratch)
      (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  by_cases ht0 : t = .float .d
  · subst ht0
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases d with
    | gpr _ => dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc; cases hc
    | vec vd =>
      dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc
      exact x64EmitF64BitBin_core isAnd hc hpaV hhold (by cases isAnd <;> exact hwp)
  · by_cases ht1 : t = .pair (.float .d) (.float .d)
    · subst ht1
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
      rcases vs with ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨⟩⟩
      cases d with
      | gpr _ => dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc; cases hc
      | vec vd =>
        dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc
        cases hla : stageV2F64Arg .mm14 .mm15 pa with
        | none => cases pa <;> simp [stageV2F64Arg] at hla <;> simp [bind, Option.bind] at hc
        | some pra =>
          cases hlb : stageV2F64Arg .mm15 vd pb with
          | none =>
          cases pb <;> simp [stageV2F64Arg] at hlb <;> cases pa <;> simp [bind, Option.bind] at hc
          | some prb =>
            have hc' : Option.bind (some pra) (fun (la, ra) =>
                Option.bind (some prb) (fun (lb, rb) =>
                let (la', ra') := if rb == .mm15 && ra == vd then
                  (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], .mm14)
                else (la, ra)
                let op := if isAnd then x64Avx128I (.vpand (.xmm vd) (.xmm ra') (.avx (.xmm rb)))
                  else x64Avx128I (.vpxor (.xmm vd) (.xmm ra') (.avx (.xmm rb)))
                some (la' ++ lb ++ [op], maskNone))) = some (c, clob) := by
              cases pa <;> cases pb <;> simp [stageV2F64Arg] at hla hlb <;>
                first | (subst hla; subst hlb; exact hc) | cases hla | cases hlb
            dsimp only [bind, Option.bind] at hc'
            rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hc'; rcases hc' with ⟨rfl, rfl⟩
            rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
            have hdV' : vd ∉ x64VecScratch := hdV vd (by simp [tupDstVecs])
            apply vecFallsTo_of_wp
            simp only [emitClean_append, emitClean_cons, emitClean_nil]
            refine Program.wp.append
              (by rw [← emitClean_append]; exact x64StageV2F64Pair_wp hdV' hpaV hha hhb hla hlb) ?_
            rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
            let ra' := (if rb == .mm15 && ra == vd then
              (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], RegMm.mm14)
              else (la, ra)).2
            have hra2' : (s2.zmms.get512 ra').setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1) := hra2
            cases isAnd
            · simp only [Bool.false_eq_true, ↓reduceIte] at hwp ⊢
              refine Program.wp.mono (Directive.FallsTo.wp (vpxor128_reg_fallsTo vd ra' rb s2)) ?_
              rintro s' rfl
              refine ⟨⟨⟨((a0 ^^^ b0, a1 ^^^ b1), ()), hwp,
                .cons (vecHolds_v2f64_of_setWidth ?_) .nil⟩, hd2⟩,
                vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
                  (fun vr hvr => by
                    simp only [tupDstVecs, tupFlatMap, PDst.vecs, List.cons_append, List.nil_append,
                      x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
                    dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
                      hv2 vr hvr.1 hvr.2.1 hvr.2.2])
                  (Or.inr hs2)⟩
              dsimp only [x64Mach]
              rw [RegZmms.get512_set_xmm_same,
                BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512),
                BitVec.setWidth_eq]
              simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
              rw [hra2', hrb2]; bv_bit_grind [Ty.vec, toBits]
            · simp only [↓reduceIte] at hwp ⊢
              refine Program.wp.mono (Directive.FallsTo.wp (vpand128_reg_fallsTo vd ra' rb s2)) ?_
              rintro s' rfl
              refine ⟨⟨⟨((a0 &&& b0, a1 &&& b1), ()), hwp,
                .cons (vecHolds_v2f64_of_setWidth ?_) .nil⟩, hd2⟩,
                vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
                  (fun vr hvr => by
                    simp only [tupDstVecs, tupFlatMap, PDst.vecs, List.cons_append, List.nil_append,
                      x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
                    dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
                      hv2 vr hvr.1 hvr.2.1 hvr.2.2])
                  (Or.inr hs2)⟩
              dsimp only [x64Mach]
              rw [RegZmms.get512_set_xmm_same,
                BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512),
                BitVec.setWidth_eq]
              simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
              rw [hra2', hrb2]; bv_bit_grind [Ty.vec, toBits]
    · by_cases ht2 : t = .pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d))
      · subst ht2
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
        rcases vs with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟩⟩
        cases d with
        | gpr _ => dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc; cases hc
        | vec vd =>
          dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc
          cases isAnd
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc hwp
            refine x64EmitV4F64Bin_spec
              (fun d s1 s2 => x64AvxI .w256 (.vpxor (.ymm d) (.ymm s1) (.avx (.ymm s2))))
              (· ^^^ ·) ?_ hwp hc hpaV hhold
            intro d s1 s2 st _ p next jmp Q hk; simp only [t_step_simp]
            dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
            rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
            have hxor : ∀ x y : BitVec 256, x ^^^ y = BitVec.packedBinOp 64 (· ^^^ ·) x y := by
              intro x y
              have hxb : x = toBits (Ty.vec 2 f64)
                  ((x.extractLsb' 0 64, x.extractLsb' 64 64),
                   (x.extractLsb' 128 64, x.extractLsb' 192 64)) := by
                bv_bit_grind [Ty.vec, toBits]
              have hyb : y = toBits (Ty.vec 2 f64)
                  ((y.extractLsb' 0 64, y.extractLsb' 64 64),
                   (y.extractLsb' 128 64, y.extractLsb' 192 64)) := by
                bv_bit_grind [Ty.vec, toBits]
              have h1 : x ^^^ y =
                  toBits (Ty.vec 2 f64)
                    ((x.extractLsb' 0 64, x.extractLsb' 64 64),
                     (x.extractLsb' 128 64, x.extractLsb' 192 64)) ^^^
                  toBits (Ty.vec 2 f64)
                    ((y.extractLsb' 0 64, y.extractLsb' 64 64),
                     (y.extractLsb' 128 64, y.extractLsb' 192 64)) := by
                rw [← hxb, ← hyb]
              have h2 : BitVec.packedBinOp 64 (· ^^^ ·) x y =
                  BitVec.packedBinOp 64 (· ^^^ ·)
                    (toBits (Ty.vec 2 f64)
                      ((x.extractLsb' 0 64, x.extractLsb' 64 64),
                       (x.extractLsb' 128 64, x.extractLsb' 192 64)))
                    (toBits (Ty.vec 2 f64)
                      ((y.extractLsb' 0 64, y.extractLsb' 64 64),
                       (y.extractLsb' 128 64, y.extractLsb' 192 64))) := by
                rw [← hxb, ← hyb]
              rw [h1, h2, packedBinOp64_v4f64]; bv_bit_grind [Ty.vec, toBits]
            rw [hxor]; exact hk _ rfl
          · simp only [↓reduceIte] at hc hwp
            refine x64EmitV4F64Bin_spec
              (fun d s1 s2 => x64AvxI .w256 (.vpand (.ymm d) (.ymm s1) (.avx (.ymm s2))))
              (· &&& ·) ?_ hwp hc hpaV hhold
            intro d s1 s2 st _ p next jmp Q hk; simp only [t_step_simp]
            dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
            rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
            have hand : ∀ x y : BitVec 256, x &&& y = BitVec.packedBinOp 64 (· &&& ·) x y := by
              intro x y
              have hxb : x = toBits (Ty.vec 2 f64)
                  ((x.extractLsb' 0 64, x.extractLsb' 64 64),
                   (x.extractLsb' 128 64, x.extractLsb' 192 64)) := by
                bv_bit_grind [Ty.vec, toBits]
              have hyb : y = toBits (Ty.vec 2 f64)
                  ((y.extractLsb' 0 64, y.extractLsb' 64 64),
                   (y.extractLsb' 128 64, y.extractLsb' 192 64)) := by
                bv_bit_grind [Ty.vec, toBits]
              have h1 : x &&& y =
                  toBits (Ty.vec 2 f64)
                    ((x.extractLsb' 0 64, x.extractLsb' 64 64),
                     (x.extractLsb' 128 64, x.extractLsb' 192 64)) &&&
                  toBits (Ty.vec 2 f64)
                    ((y.extractLsb' 0 64, y.extractLsb' 64 64),
                     (y.extractLsb' 128 64, y.extractLsb' 192 64)) := by
                rw [← hxb, ← hyb]
              have h2 : BitVec.packedBinOp 64 (· &&& ·) x y =
                  BitVec.packedBinOp 64 (· &&& ·)
                    (toBits (Ty.vec 2 f64)
                      ((x.extractLsb' 0 64, x.extractLsb' 64 64),
                       (x.extractLsb' 128 64, x.extractLsb' 192 64)))
                    (toBits (Ty.vec 2 f64)
                      ((y.extractLsb' 0 64, y.extractLsb' 64 64),
                       (y.extractLsb' 128 64, y.extractLsb' 192 64))) := by
                rw [← hxb, ← hyb]
              rw [h1, h2, packedBinOp64_v4f64]; bv_bit_grind [Ty.vec, toBits]
            rw [hand]; exact hk _ rfl
      · exfalso
        have hnone : x64EmitF64VecBitBinIns isAnd pas dsts = none := by
          unfold x64EmitF64VecBitBinIns
          cases hs : f64VecShape? t with
          | none => rfl
          | some sh =>
            cases sh
            · exact absurd rfl ht0
            · exact absurd rfl ht1
            · exact absurd rfl ht2
            · exact absurd rfl ht3
        rw [hnone] at hc; cases hc

/-! ## 6. VEX128/VEX256 `mkpair` / `unpair` Bridges (`f64 ↔ v2f64 ↔ v4f64`) -/

public theorem x64EmitMkpairF64_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [Ty.vec 1 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitMkpairIns (a := f64) (b := f64) (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : P ((va, vb), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 1 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitMkpairIns, f64VecShape?] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨hra, hwa⟩ := stageF64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  have hne15 : ra ≠ .mm15 := by rcases hra with ⟨_, h2⟩ | rfl; exact h2; decide
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr (by simp [pargVecs])))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := stageF64_wp .mm15 hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.append hwb ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
  refine Program.wp.mono (Directive.FallsTo.wp (vunpcklpd128_fallsTo vd ra rb s2)) ?_
  rintro s' rfl
  refine ⟨⟨⟨((va, vb), ()), hwp, .cons (vecHolds_v2f64_of_setWidth ?_) .nil⟩, hd2.trans hd1⟩,
    vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
        (hg1 r (ne_of_not_mem_x64Scratch hr).1))
      (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hvr
        dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
          hv2 vr hvr.2.2, hv1 vr hvr.2.1])
      (Or.inr (hs2.trans hs1))⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512),
    BitVec.setWidth_eq]
  simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
  rw [hv2 ra hne15]
  unfold BitVec.packedBinOp BitVec.ofLanes BitVec.lane
  simp only [show (128 : Nat) / 128 = 1 from rfl, List.range, List.range.loop,
    List.foldl_cons, List.foldl_nil, Nat.mul_zero]
  have ha' : (((s1.zmms.get512 ra).setWidth 128).extractLsb' 0 128).extractLsb' 0 64 = va := by
    have : (((s1.zmms.get512 ra).setWidth 128).extractLsb' 0 128).extractLsb' 0 64 =
        (s1.zmms.get512 ra).setWidth 64 := by bv_bit_grind
    rw [this, hra1]
  have hb' : (((s2.zmms.get512 rb).setWidth 128).extractLsb' 0 128).extractLsb' 0 64 = vb := by
    have : (((s2.zmms.get512 rb).setWidth 128).extractLsb' 0 128).extractLsb' 0 64 =
        (s2.zmms.get512 rb).setWidth 64 := by bv_bit_grind
    rw [this, hrb2]
  rw [ha', hb']; bv_bit_grind [Ty.vec, toBits]

public theorem x64EmitMkpairV2F64_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 b0 b1 : BitVec 64} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitMkpairIns (a := Ty.vec 1 f64) (b := Ty.vec 1 f64)
      (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 1 f64, Ty.vec 1 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 1 f64, Ty.vec 1 f64])
      (pa, pb, ()) ((a0, a1), (b0, b1), ()))
    (hwp : P (((a0, a1), (b0, b1)), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitMkpairIns, f64VecShape?] at hc
  cases hla : stageV2F64Arg .mm14 .mm15 pa with
  | none => cases pa <;> simp [stageV2F64Arg] at hla <;> simp [bind, Option.bind] at hc
  | some pra =>
    cases hlb : stageV2F64Arg .mm15 vd pb with
    | none =>
          cases pb <;> simp [stageV2F64Arg] at hlb <;> cases pa <;> simp [bind, Option.bind] at hc
    | some prb =>
      have hc' : Option.bind (some pra) (fun (la, ra) => Option.bind (some prb) (fun (lb, rb) =>
          let (la', ra') := if rb == .mm15 && ra == vd then
            (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], .mm14)
                else (la, ra)
          some (la' ++ lb ++
            [x64AvxI .w256 (.vinsertf128 (.ymm vd) (.ymm ra') (.avx (.xmm rb)) (.int64 1))],
            maskNone))) =
          some (c, clob) := by
        cases pa <;> cases pb <;> simp [stageV2F64Arg] at hla hlb <;>
          first | (subst hla; subst hlb; exact hc) | cases hla | cases hlb
      dsimp only [bind, Option.bind] at hc'
      rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hc'; rcases hc' with ⟨rfl, rfl⟩
      rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
      apply vecFallsTo_of_wp
      simp only [emitClean_append, emitClean_cons, emitClean_nil]
      refine Program.wp.append
        (by rw [← emitClean_append]; exact x64StageV2F64Pair_wp hdV hpaV hha hhb hla hlb) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      let ra' := (if rb == .mm15 && ra == vd then
        (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], RegMm.mm14)
        else (la, ra)).2
      refine Program.wp.mono (Directive.FallsTo.wp (vinsertf128_1_fallsTo vd ra' rb s2)) ?_
      rintro s' rfl
      refine ⟨⟨⟨(((a0, a1), (b0, b1)), ()), hwp, .cons (vecHolds_v4f64_of_setWidth ?_) .nil⟩, hd2⟩,
        vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            dsimp only; rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
              hv2 vr hvr.1 hvr.2.1 hvr.2.2])
          (Or.inr hs2)⟩
      dsimp only [x64Mach]
      rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
        BitVec.setWidth_eq]
      simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
      have ha' : ((s2.zmms.get512 ra').setWidth 256).extractLsb' 0 128 =
          toBits (Ty.vec 1 f64) (a0, a1) := by
        have : ((s2.zmms.get512 ra').setWidth 256).extractLsb' 0 128 =
            (s2.zmms.get512 ra').setWidth 128 := by
          bv_bit_grind
        rw [this]; exact hra2
      rw [ha', hrb2]; bv_bit_grind [Ty.vec, toBits]

public theorem x64EmitUnpairF64_spec {h : Host} {k : Nat} {v0 v1 : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 1 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 : BitVec 64} {P : Tup Val [f64, f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUnpairIns (a := f64) (b := f64) (pa, ()) (.vec v0, .vec v1, ()) = some (c, clob))
    (hdV : ∀ vr ∈ [v0, v1], vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 1 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 1 f64]) (pa, ()) ((a0, a1), ()))
    (hwp : P (a0, a1, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([v0, v1] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64, f64])
        (.vec v0, .vec v1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitUnpairIns, f64VecShape?] at hc
  by_cases h01 : v0 = v1
  · subst h01; simp [regMm_beq_self] at hc
  · simp only [regMm_beq_false h01, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hhold with _ | ⟨hha, _⟩
    have hv0 := ne_of_not_mem_x64VecScratch (hdV v0 (by simp))
    have hv1 := ne_of_not_mem_x64VecScratch (hdV v1 (by simp))
    cases pa with
    | gpr _ => cases hc
    | vec vs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      have hvs := ne_of_not_mem_x64VecScratch (hpaV vs (by simp [tupArgVecs]))
      apply vecFallsTo_of_wp
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (vunpckhpd128_fallsTo .mm14 vs vs s)) ?_
      rintro s1 rfl
      refine Program.wp.cons (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg v0 vs _)) ?_
      rintro s2 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg v1 .mm14 _)) ?_
      rintro s' rfl
      have h128 : (s.zmms.get512 vs).setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1) := hha.2
      have hlo : (s.zmms.get512 vs).setWidth 64 = a0 := by
        have h64 := congrArg (BitVec.setWidth 64) h128
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)] at h64
        rw [h64]; bv_bit_grind [Ty.vec, toBits]
      have hhi : (BitVec.packedBinOp 128
          (fun x y => ((y.extractLsb' 64 64) ++ (x.extractLsb' 64 64)).setWidth 128)
          (s.zmms.get (.xmm vs)) (s.zmms.get (.xmm vs))).setWidth 64 = a1 := by
        simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits, h128]
        unfold BitVec.packedBinOp BitVec.ofLanes BitVec.lane
        simp only [show (128 : Nat) / 128 = 1 from rfl, List.range, List.range.loop,
          List.foldl_cons, List.foldl_nil, Nat.mul_zero]
        bv_bit_grind [Ty.vec, toBits]
      refine ⟨⟨⟨(a0, a1, ()), hwp, .cons (vecHolds_f64_local ?_)
        (.cons (vecHolds_f64_local ?_) .nil)⟩, rfl⟩,
        vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.2.1),
            RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.2.2.1)]) (Or.inr rfl)⟩
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm h01), RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq,
          RegZmms.get512_set_xmm_of_ne _ hvs.1.symm, hlo]
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq,
          RegZmms.get512_set_xmm_of_ne _ hv0.1, RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512), hhi]
    | imm ca =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      rcases hha with rfl
      apply vecFallsTo_of_wp; rw [emitClean_append]
      refine Program.wp.append (x64Movi64_wp v0 a0 s) ?_
      rintro s1 ⟨hd1, hs1, hg1, hv1', h0⟩
      refine Program.wp.mono (x64Movi64_wp v1 a1 s1) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2', h1⟩
      refine ⟨⟨⟨(a0, a1, ()), hwp, .cons (vecHolds_f64_local ?_)
        (.cons (vecHolds_f64_local ?_) .nil)⟩, hd2.trans hd1⟩,
        vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
            (hg1 r (ne_of_not_mem_x64Scratch hr).1))
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            rw [hv2' vr hvr.2.1, hv1' vr hvr.1]) (Or.inr (hs2.trans hs1))⟩
      · dsimp only [x64Mach]; rw [hv2' v0 h01, h0, setWidth_512_128_64_local]
      · dsimp only [x64Mach]; rw [h1, setWidth_512_128_64_local]

public theorem x64EmitUnpairV2F64_spec {h : Host} {k : Nat} {v0 v1 : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 a2 a3 : BitVec 64} {P : Tup Val [Ty.vec 1 f64, Ty.vec 1 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUnpairIns (a := Ty.vec 1 f64) (b := Ty.vec 1 f64)
      (pa, ()) (.vec v0, .vec v1, ()) = some (c, clob))
    (hdV : ∀ vr ∈ [v0, v1], vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64]) (pa, ()) (((a0, a1), (a2, a3)), ()))
    (hwp : P ((a0, a1), (a2, a3), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([v0, v1] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 1 f64, Ty.vec 1 f64])
        (.vec v0, .vec v1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitUnpairIns, f64VecShape?] at hc
  by_cases h01 : v0 = v1
  · subst h01; simp [regMm_beq_self] at hc
  · simp only [regMm_beq_false h01, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hhold with _ | ⟨hha, _⟩
    have hv0 := ne_of_not_mem_x64VecScratch (hdV v0 (by simp))
    have hv1 := ne_of_not_mem_x64VecScratch (hdV v1 (by simp))
    cases pa with
    | gpr _ => cases hc
    | vec vs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      have hvs := ne_of_not_mem_x64VecScratch (hpaV vs (by simp [tupArgVecs]))
      apply vecFallsTo_of_wp
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (vextractf128_1_fallsTo .mm14 vs s)) ?_
      rintro s1 rfl
      refine Program.wp.cons (Directive.FallsTo.wp (vmovups128_reg_fallsTo v0 vs _)) ?_
      rintro s2 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (vmovups128_reg_fallsTo v1 .mm14 _)) ?_
      rintro s' rfl
      have h256 :
          (s.zmms.get512 vs).setWidth 256 = toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) := hha.2
      have hlo : (s.zmms.get512 vs).setWidth 128 = toBits (Ty.vec 1 f64) (a0, a1) := by
        have h128 := congrArg (BitVec.setWidth 128) h256
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 256)] at h128
        rw [h128]; bv_bit_grind [Ty.vec, toBits]
      have hhi : ((s.zmms.get512 vs).setWidth 256).extractLsb' 128 128 =
          toBits (Ty.vec 1 f64) (a2, a3) := by
        rw [h256]; bv_bit_grind [Ty.vec, toBits]
      refine ⟨⟨⟨((a0, a1), (a2, a3), ()), hwp, .cons (vecHolds_v2f64_of_setWidth ?_)
        (.cons (vecHolds_v2f64_of_setWidth ?_) .nil)⟩, rfl⟩,
        vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.2.1),
            RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.2.2.1)]) (Or.inr rfl)⟩
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm h01), RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq,
          RegZmms.get512_set_xmm_of_ne _ hvs.1.symm, hlo]
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq,
          RegZmms.get512_set_xmm_of_ne _ hv0.1, RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq]
        simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
        exact hhi
    | imm ca =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      rcases hha with rfl
      apply vecFallsTo_of_wp; rw [emitClean_append]
      refine Program.wp.append (x64Movi128Vex_wp v0 .mm14 hv0.1.symm a0 a1 s) ?_
      rintro s1 ⟨hd1, hs1, hg1, hv1', h0⟩
      refine Program.wp.mono (x64Movi128Vex_wp v1 .mm14 hv1.1.symm a2 a3 s1) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2', h1⟩
      refine ⟨⟨⟨((a0, a1), (a2, a3), ()), hwp, .cons (vecHolds_v2f64_of_setWidth ?_)
        (.cons (vecHolds_v2f64_of_setWidth ?_) .nil)⟩, hd2.trans hd1⟩,
        vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
            (hg1 r (ne_of_not_mem_x64Scratch hr).1))
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            rw [hv2' vr hvr.2.1 hvr.2.2.1, hv1' vr hvr.1 hvr.2.2.1]) (Or.inr (hs2.trans hs1))⟩
      · dsimp only [x64Mach]; rw [hv2' v0 h01 hv0.1, h0]
      · dsimp only [x64Mach]; exact h1

private theorem vfmadd231sd_mem_fallsTo (addr : AddrExpr) (a : BitVec 64) (vd r1 : RegMm)
    (i : Int) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 8 = some i) :
    Directive.FallsTo (x64Avx128 (.vfmadd231sd (.xmm vd) (.xmm r1) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 vd).setWidth 128).replaceLow
          (sseFma231_64 ((s.zmms.get512 vd).setWidth 64)
            ((s.zmms.get512 r1).setWidth 64) (BitVec.ofInt 64 i)))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [load_All_of_loadInt _ _ .W64 _ _ i hload, RegZmms.get_eq_setWidth,
    RegZmms.get_eq_setWidth, AvxReg.base, take_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

private theorem vfmadd231pd256_mem_fallsTo (addr : AddrExpr) (a : BitVec 64) (vd r1 : RegMm)
    (i : Int) (s : MachineData)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hload : Mem.loadInt s.dmem a 32 = some i) :
    Directive.FallsTo (x64Avx .w256 (.vfmadd231pd (.ymm vd) (.ymm r1) (.mem addr))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.ymm vd)
        (BitVec.packedTerOp 64 sseFma231_64 ((s.zmms.get512 vd).setWidth 256)
          ((s.zmms.get512 r1).setWidth 256) (BitVec.ofInt 256 i))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
  simp only [t_step_simp, haddr p]
  rw [loadAvx_All_of_loadInt _ _ .W256 _ _ i hload, RegZmms.get_eq_setWidth,
    RegZmms.get_eq_setWidth]
  exact hk _ rfl

private theorem x64EmitFmaMem_f64_spec {h : Host} {k : Nat} {vd ra rvc : RegMm}
    {addrB : AddrArg Reg64} {ins : List Instr} {clob : FlagMask}
    {va vB vc : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hva : x64AddrValid addrB = true)
    (hci :
      (let (pre, memAddr) := x64AddrPrepIns addrB
       if rvc == vd then
         some (pre ++ [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra) (.mem memAddr))], maskNone)
       else
         let (sa, ra') :=
           if ra == vd then ([x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))], .mm14) else ([], ra)
         some (sa ++ [x64Avx128I (.vmovq (.xmm vd) (.xmm rvc))] ++ pre ++
           [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra') (.mem memAddr))], maskNone)) =
      some (ins, clob))
    (haR : ∀ r ∈ addrB.regs, r ∉ x64Scratch)
    (hvd : vd ∉ x64VecScratch) (hra' : ra ∉ x64VecScratch) (hrvc' : rvc ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s f64 (.vec ra) va)
    (hload : loadVal (x64Mach.mem s) f64 (addrB.eval (x64Mach.getGpr s)) = some vB)
    (hhc : x64Mach.PArgHolds s f64 (.vec rvc) vc)
    (hwp : OpCode.wp (.ffma f64) (va, vB, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean ins) x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ x64Mach.PDstHolds s' f64 (.vec vd) r.1) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  have _hva := hva
  have hneVd := ne_of_not_mem_x64VecScratch hvd
  have hrvc := ne_of_not_mem_x64VecScratch hrvc'
  have _hra := ne_of_not_mem_x64VecScratch hra'
  simp only [loadVal, Option.bind_eq_some_iff, Option.some.injEq] at hload
  obtain ⟨im, him, rfl⟩ := hload
  have hP0 : P (sseFma231_64 vc va (BitVec.ofInt 64 im), ()) :=
    sseFma231_64_wp va (BitVec.ofInt 64 im) vc (fun r => P (r, ())) hwp
  have hha64 : (s.zmms.get512 ra).setWidth 64 = va := hha.2
  have hhc64 : (s.zmms.get512 rvc).setWidth 64 = vc := hhc.2
  by_cases hcv : rvc = vd
  · subst hcv
    simp only [regMm_beq_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
    rcases hci with ⟨rfl, rfl⟩
    apply vecFallsTo_of_wp
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    have hprep := x64AddrPrep_fallsTo haR (s := s)
    dsimp only [x64AddrPrep] at hprep
    refine Program.wp.append hprep ?_
    rintro s1 ⟨hd1, hs1, hz1, hg1, haddr1⟩
    refine Program.wp.mono (Directive.FallsTo.wp
      (vfmadd231sd_mem_fallsTo (x64AddrPrepIns addrB).2 (addrB.eval s.regs.get64) rvc ra im s1
        (fun {_} p => haddr1 p) (hd1 ▸ him))) ?_
    rintro s' rfl
    refine ⟨⟨⟨_, hP0, vecHolds_f64_local ?_⟩, hd1⟩,
      vecFrame_upd (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
          dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hz1])
        (Or.inr hs1)⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      setWidth_replaceLow (by decide : 64 ≤ 128), hz1, hhc64, hha64]
  · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hci
    rcases hci with ⟨rfl, rfl⟩
    apply vecFallsTo_of_wp
    simp only [emitClean_append, emitClean_cons, emitClean_nil, List.cons_append,
      List.nil_append, List.append_assoc]
    let paSave := if ra == vd then
      ([x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))], RegMm.mm14) else ([], ra)
    let sa := paSave.1; let ra' := paSave.2
    have hsave : @Program.wp h (emitClean sa)
        (fun s1 => s1.dmem = s.dmem ∧ s1.status = s.status ∧ s1.regs = s.regs ∧
          (∀ vr, vr ≠ .mm14 → s1.zmms.get512 vr = s.zmms.get512 vr) ∧
          (s1.zmms.get512 ra').setWidth 64 = va ∧ ra' ≠ vd)
        (fun _ _ => False) s := by
      dsimp only [sa, ra', paSave]; by_cases hav : ra = vd
      · subst hav; simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg .mm14 ra s)) ?_
        rintro s1 rfl
        refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _,
          ?_, hneVd.1.symm⟩
        rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq, hha64]
      · simp only [regMm_beq_false hav, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
        exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, hha64, hav⟩
    refine Program.wp.append hsave ?_
    rintro s1 ⟨hd1, hs1, hg1, hz1, hra1, hneRa⟩
    refine Program.wp.cons (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg vd rvc s1)) ?_
    rintro s2 rfl
    let z2 := s1.zmms.set (.xmm vd) (((s1.zmms.get512 rvc).setWidth 64).setWidth 128)
    have hprep := x64AddrPrep_fallsTo haR (s := { s1 with zmms := z2 })
    dsimp only [x64AddrPrep, z2] at hprep
    refine Program.wp.append hprep ?_
    rintro s3 ⟨hd3, hs3, hz3, hg3, haddr3⟩
    have hev3 : addrB.eval s1.regs.get64 = addrB.eval s.regs.get64 := by rw [hg1]
    refine Program.wp.mono (Directive.FallsTo.wp
      (vfmadd231sd_mem_fallsTo (x64AddrPrepIns addrB).2 (addrB.eval s1.regs.get64) vd ra' im s3
        (fun {_} p => haddr3 p) (by rw [hd3, hd1, hev3]; exact him))) ?_
    rintro s' rfl
    refine ⟨⟨⟨_, hP0, vecHolds_f64_local ?_⟩, hd3.trans hd1⟩,
      vecFrame_upd (fun r hr => by rw [hg3 r (ne_of_not_mem_x64Scratch hr).1, hg1])
        (fun vr hvr => by
          simp only [x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hz3,
            RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hz1 vr hvr.2.1])
        (Or.inr (hs3.trans hs1))⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      setWidth_replaceLow (by decide : 64 ≤ 128), hz3, RegZmms.get512_set_xmm_same,
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
      BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq,
      hz1 rvc hrvc.1, hhc64, RegZmms.get512_set_xmm_of_ne _ hneRa.symm, hra1]

private theorem x64EmitFmaMem_v4f64_spec {h : Host} {k : Nat} {vd ra rvc : RegMm}
    {addrB : AddrArg Reg64} {ins : List Instr} {clob : FlagMask}
    {va vB vc : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hci :
      (let (pre, memAddr) := x64AddrPrepIns addrB
       let vmov256 (d s : RegMm) := x64AvxI .w256 (.vmovups (.avx (.ymm d)) (.avx (.ymm s)))
       if rvc == vd then
         some (pre ++ [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm ra) (.mem memAddr))], maskNone)
       else
         let (sa, ra') := if ra == vd then ([vmov256 .mm14 vd], .mm14) else ([], ra)
         some (sa ++ [vmov256 vd rvc] ++ pre ++
           [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm ra') (.mem memAddr))], maskNone)) =
      some (ins, clob))
    (haR : ∀ r ∈ addrB.regs, r ∉ x64Scratch)
    (hvd : vd ∉ x64VecScratch) (hrvc' : rvc ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 2 f64) (.vec ra) va)
    (hload : loadVal (x64Mach.mem s) (Ty.vec 2 f64) (addrB.eval (x64Mach.getGpr s)) = some vB)
    (hhc : x64Mach.PArgHolds s (Ty.vec 2 f64) (.vec rvc) vc)
    (hwp : OpCode.wp (.ffma (Ty.vec 2 f64)) (va, vB, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean ins) x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ x64Mach.PDstHolds s' (Ty.vec 2 f64) (.vec vd) r.1) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  have hneVd := ne_of_not_mem_x64VecScratch hvd
  have hrvc := ne_of_not_mem_x64VecScratch hrvc'
  rcases va with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases vc with ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩
  simp only [loadVal, Option.bind_eq_some_iff, Option.some.injEq] at hload
  obtain ⟨im, him, rfl⟩ := hload
  have hvb : toBits (Ty.vec 2 f64) (ofBits (Ty.vec 2 f64) (BitVec.ofInt 256 im)) =
      BitVec.ofInt 256 im := toBits_ofBits (Ty.vec 2 f64) _
  rcases hbEq : ofBits (Ty.vec 2 f64) (BitVec.ofInt 256 im) with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rw [hbEq] at hvb
  have hwp' : OpCode.wp (.ffma (Ty.vec 2 f64))
      (((a0, a1), (a2, a3)), ((b0, b1), (b2, b3)), ((c0, c1), (c2, c3)), ()) P := by
    change OpCode.wp (.ffma (Ty.vec 2 f64))
      (((a0, a1), (a2, a3)), ofBits (Ty.vec 2 f64) (BitVec.ofInt 256 im),
        ((c0, c1), (c2, c3)), ()) P at hwp
    rwa [hbEq] at hwp
  have hP0 : P (((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
      (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)), ()) := by
    dsimp only [OpCode.wp, Ty.vec, liftFloatRel3] at hwp'
    have h0 := sseFma231_64_wp a0 b0 c0 _ hwp'
    have h1 := sseFma231_64_wp a1 b1 c1 _ h0
    have h2 := sseFma231_64_wp a2 b2 c2 _ h1
    exact sseFma231_64_wp a3 b3 c3 _ h2
  have hha256 : (s.zmms.get512 ra).setWidth 256 =
      toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) := hha.2
  have hhc256 : (s.zmms.get512 rvc).setWidth 256 =
      toBits (Ty.vec 2 f64) ((c0, c1), (c2, c3)) := hhc.2
  by_cases hcv : rvc = vd
  · subst hcv
    simp only [regMm_beq_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
    rcases hci with ⟨rfl, rfl⟩
    apply vecFallsTo_of_wp
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    have hprep := x64AddrPrep_fallsTo haR (s := s)
    dsimp only [x64AddrPrep] at hprep
    refine Program.wp.append hprep ?_
    rintro s1 ⟨hd1, hs1, hz1, hg1, haddr1⟩
    refine Program.wp.mono (Directive.FallsTo.wp
      (vfmadd231pd256_mem_fallsTo (x64AddrPrepIns addrB).2 (addrB.eval s.regs.get64)
        rvc ra im s1 (fun {_} p => haddr1 p) (hd1 ▸ him))) ?_
    rintro s' rfl
    refine ⟨⟨⟨_, hP0, vecHolds_v4f64_of_setWidth ?_⟩, hd1⟩,
      vecFrame_upd (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
          dsimp only; rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1), hz1])
        (Or.inr hs1)⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, hz1, hhc256, hha256, ← hvb]
    exact packedTerOp64_v4f64 sseFma231_64 c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3
  · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at hci
    rcases hci with ⟨rfl, rfl⟩
    apply vecFallsTo_of_wp
    simp only [emitClean_append, emitClean_cons, emitClean_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    let paSave := if ra == vd then
      ([x64AvxI .w256 (.vmovups (.avx (.ymm .mm14)) (.avx (.ymm vd)))], RegMm.mm14)
      else ([], ra)
    let sa := paSave.1; let ra' := paSave.2
    have hsave : @Program.wp h (emitClean sa)
        (fun s1 => s1.dmem = s.dmem ∧ s1.status = s.status ∧ s1.regs = s.regs ∧
          (∀ vr, vr ≠ .mm14 → s1.zmms.get512 vr = s.zmms.get512 vr) ∧
          (s1.zmms.get512 ra').setWidth 256 =
            toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) ∧ ra' ≠ vd)
        (fun _ _ => False) s := by
      dsimp only [sa, ra', paSave]; by_cases hav : ra = vd
      · subst hav
        simp only [regMm_beq_self, ↓reduceIte, emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo .mm14 ra s)) ?_
        rintro s1 rfl
        refine ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_ymm_of_ne _ hvr.symm _,
          ?_, hneVd.1.symm⟩
        rw [RegZmms.get512_set_ymm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq, hha256]
      · simp only [regMm_beq_false hav, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
        exact Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, hha256, hav⟩
    refine Program.wp.append hsave ?_
    rintro s1 ⟨hd1, hs1, hg1, hz1, hra1, hneRa⟩
    refine Program.wp.cons (Directive.FallsTo.wp (vmovups256_reg_fallsTo vd rvc s1)) ?_
    rintro s2 rfl
    let z2 := s1.zmms.set (.ymm vd) ((s1.zmms.get512 rvc).setWidth 256)
    have hprep := x64AddrPrep_fallsTo haR (s := { s1 with zmms := z2 })
    dsimp only [x64AddrPrep, z2] at hprep
    refine Program.wp.append hprep ?_
    rintro s3 ⟨hd3, hs3, hz3, hg3, haddr3⟩
    have hev3 : addrB.eval s1.regs.get64 = addrB.eval s.regs.get64 := by rw [hg1]
    refine Program.wp.mono (Directive.FallsTo.wp
      (vfmadd231pd256_mem_fallsTo (x64AddrPrepIns addrB).2 (addrB.eval s1.regs.get64)
        vd ra' im s3 (fun {_} p => haddr3 p) (by rw [hd3, hd1, hev3]; exact him))) ?_
    rintro s' rfl
    refine ⟨⟨⟨_, hP0, vecHolds_v4f64_of_setWidth ?_⟩, hd3.trans hd1⟩,
      vecFrame_upd (fun r hr => by rw [hg3 r (ne_of_not_mem_x64Scratch hr).1, hg1])
        (fun vr hvr => by
          simp only [x64VecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1), hz3,
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1), hz1 vr hvr.2.1])
        (Or.inr (hs3.trans hs1))⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_ymm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, hz3, RegZmms.get512_set_ymm_same,
      BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512),
      BitVec.setWidth_eq, hz1 rvc hrvc.1, hhc256,
      RegZmms.get512_set_ymm_of_ne _ hneRa.symm, hra1, ← hvb]
    exact packedTerOp64_v4f64 sseFma231_64 c0 c1 c2 c3 a0 a1 a2 a3 b0 b1 b2 b3

public theorem x64EmitFmaMem_spec {h : Host} {k : Nat} {t : Ty} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode t} {addrB : AddrArg Reg64}
    {pc : PArg Reg64 RegMm CondCode t} {c : List Directive} {clob : FlagMask}
    {va vB vc : Val t} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitFmaMem t vd pa addrB pc = some (c, clob))
    (haR : ∀ r ∈ addrB.regs, r ∉ x64Scratch)
    (hvd : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ pa.vecs ++ pc.vecs, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s t pa va)
    (hload : loadVal (x64Mach.mem s) t (addrB.eval (x64Mach.getGpr s)) = some vB)
    (hhc : x64Mach.PArgHolds s t pc vc)
    (hwp : OpCode.wp (.ffma t) (va, vB, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k c x64Scratch (vd :: x64VecScratch) clob s
      (fun s' => (∃ r, P r ∧ x64Mach.PDstHolds s' t (.vec vd) r.1) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitFmaMem, emitCleanPair] at hc
  obtain ⟨⟨ins, clob'⟩, hci, hce⟩ := Option.map_eq_some_iff.mp hc
  cases hce
  dsimp only [x64EmitFmaMemIns] at hci
  cases hva : x64AddrValid addrB
  · simp [hva] at hci
  simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hci
  cases t with
  | float f =>
    cases f with
    | d =>
      cases pa with
      | vec ra =>
        cases pc with
        | vec rvc =>
          exact x64EmitFmaMem_f64_spec hva hci haR hvd
            (hpaV ra (by simp [PArg.vecs])) (hpaV rvc (by simp [PArg.vecs]))
            hha hload hhc hwp
        | _ => cases hci
      | _ => cases hci
    | _ => cases hci
  | pair t1 t2 =>
    cases t1 with
    | pair t11 t12 =>
      cases t11 with
      | float f11 =>
        cases f11 with
        | d =>
          cases t12 with
          | float f12 =>
            cases f12 with
            | d =>
              cases t2 with
              | pair t21 t22 =>
                cases t21 with
                | float f21 =>
                  cases f21 with
                  | d =>
                    cases t22 with
                    | float f22 =>
                      cases f22 with
                      | d =>
                        cases pa with
                        | vec ra =>
                          cases pc with
                          | vec rvc =>
                            exact x64EmitFmaMem_v4f64_spec hci haR hvd
                              (hpaV rvc (by simp [PArg.vecs])) hha hload hhc hwp
                          | _ => cases hci
                        | _ => cases hci
                      | _ => cases hci
                    | _ => cases hci
                  | _ => cases hci
                | _ => cases hci
              | _ => cases hci
            | _ => cases hci
          | _ => cases hci
        | _ => cases hci
      | _ => cases hci
    | _ => cases hci
  | _ => cases hci

end LeanQbe.T.Amd64
