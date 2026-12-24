module

public import KrakenSDM.Proofs.VexBin
public import KrakenSDM.Proofs.Pcmpeq
import all Kraken.Mem

open Kraken.X64

/-!
# VEX `vpcmpeqb`, `vpcmpeqw`, `vpcmpeqd` and `vpcmpeqq`

Soundness and completeness of Kraken's `vpcmpeq n` (kraken#395) in the shapes it is encoded with,
VEX only (`VEX.128/256.66.0F.WIG 74`/`75`/`76 /r`, `VEX.128/256.66.0F38.WIG 29 /r` for quadwords;
the EVEX forms write a mask register, which Kraken's vector destination is not): xmm or ymm
registers 0 to 15, `src2` a register or any memory operand in scope, at both address sizes. The
forms are `VexBin` instances: the spec's `Instr_PCMPEQ` is Kraken's `lanesBinOp` of `pcmpeqLane`
(`Instr_PCMPEQ_run_c`). Neither side checks alignment; both fault on an unmapped memory operand
and clear the destination above the vector length. The spec checks no `CPUID` feature for the ymm
forms (AVX2), as for the other AVX2 forms (GAPS.md, GAP-4).
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem pcmpeq_lane_lt (aw : AvxWidth) (n : Width) (hw : aw ≠ .W512 := by decide) :
    n.toLaneWidth.bits < aw.bits := by
  cases aw <;> cases n <;> first | exact absurd rfl hw | decide

/-- `vpcmpeq n`: `VEX.128/256.66.0F` and `0F38` (`Vex3Forms.vpcmpeq`). -/
def VexBin.vpcmpeq (n : Width) : VexBin where
  k _ dst a b := .vpcmpeq n dst a b
  f aw x y := BitVec.lanesBinOp n.toLaneWidth.bits (fun x y => if x == y then BitVec.allOnes _ else 0) x y
  instr aw a b := Instr_PCMPEQ (n.bits : Int) (aw.bits : Int) a b
  rr := byWidth (Vex3Forms.vpcmpeq n).rr128 (Vex3Forms.vpcmpeq n).rr256 (Vex3Forms.vpcmpeq n).rr256
  rm := byWidth (Vex3Forms.vpcmpeq n).rm128 (Vex3Forms.vpcmpeq n).rm256 (Vex3Forms.vpcmpeq n).rm256

/-- Kraken's `vpcmpeq n` result: `packedBinOp` at the vector length, `lanesBinOp` here. -/
theorem vpcmpeq_packed (aw : AvxWidth) (n : Width) (x y : BitVec aw.bits) (h : n.toLaneWidth.bits < aw.bits) :
    BitVec.packedBinOp (simdW := aw) n.toLaneWidth (fun x y => if x == y then BitVec.allOnes _ else 0) x y h =
      (VexBin.vpcmpeq n).f aw x y :=
  packedBinOp_eq_lanesBinOp _ _ _ _ h

theorem VexBin.vpcmpeq_ok (n : Width) : (VexBin.vpcmpeq n).Ok where
  feat _ _ _ _ := rfl
  interp_rr aw d a b st p post := by
    simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
      Kraken.Effects.All, VexBin.vpcmpeq, packedBinOp_eq_lanesBinOp]
  interp_mem _ _ _ _ _ _ _ _ hd _ := by
    simp only [VexBin.vpcmpeq]
    simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
      Kraken.Effects.All, packedBinOp_eq_lanesBinOp]
    simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rw [Kraken.Effects.All_require_read_access]
    split
    · simp_all; rfl
    · simp_all [Kraken.Effects.All]
  instr_run aw hw σ x y := by
    cases aw
    · cases n
      · exact (Instr_PCMPEQ_run_c σ 8 16 (by decide) x y).trans rfl
      · exact (Instr_PCMPEQ_run_c σ 16 8 (by decide) x y).trans rfl
      · exact (Instr_PCMPEQ_run_c σ 32 4 (by decide) x y).trans rfl
      · exact (Instr_PCMPEQ_run_c σ 64 2 (by decide) x y).trans rfl
    · cases n
      · exact (Instr_PCMPEQ_run_c σ 8 32 (by decide) x y).trans rfl
      · exact (Instr_PCMPEQ_run_c σ 16 16 (by decide) x y).trans rfl
      · exact (Instr_PCMPEQ_run_c σ 32 8 (by decide) x y).trans rfl
      · exact (Instr_PCMPEQ_run_c σ 64 4 (by decide) x y).trans rfl
    · exact absurd rfl hw
  rr_ok aw hw := by
    cases aw <;> cases n <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rm_ok aw hw := by
    cases aw <;> cases n <;> first | exact absurd rfl hw | exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  rr_run aw hw dc := by
    cases aw <;> cases n
    · exact (congrFun FormName.run_VPCMPEQB_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQW_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQD_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQQ_XMMdq_XMMdq_XMMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQB_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQW_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQD_YMMqq_YMMqq_YMMqq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQQ_YMMqq_YMMqq_YMMqq dc).trans rfl
    all_goals exact absurd rfl hw
  rm_run aw hw dc := by
    cases aw <;> cases n
    · exact (congrFun FormName.run_VPCMPEQB_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQW_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQD_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQQ_XMMdq_XMMdq_MEMdq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQB_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQW_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQD_YMMqq_YMMqq_MEMqq dc).trans rfl
    · exact (congrFun FormName.run_VPCMPEQQ_YMMqq_YMMqq_MEMqq dc).trans rfl
    all_goals exact absurd rfl hw
  rows_rr aw hw d a b h16 val := by
    show vex3Rows (.vpcmpeq n) aw (.avx d) (.avx a) (.avx b) = _
    cases aw <;> cases d <;> cases a <;> cases b <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows_m aw hw d a h16 m val := by
    show vex3Rows (.vpcmpeq n) aw (.avx d) (.avx a) (.mem m) = _
    cases aw <;> cases d <;> cases a <;> first | exact absurd rfl hw |
      simp only [vex3Rows, AvxReg.base] at h16 ⊢; rw [if_pos h16]; rfl
  rows32 _ _ _ _ _ := rfl

end KrakenSDM.Spec
