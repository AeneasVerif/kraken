module

public import LeanQbe.T.Amd64.IselVecF64Bridge
import LeanQbe.T.Logic.PeelTactics

/-!
# SysV x64 Scalar `f64` (`binary64`) Instruction-Selection Soundness

Single-instruction `Directive.FallsTo` lemmas and `VecTarget.vop_spec` specifications for all
scalar IEEE-754 `binary64` operations lowered in `LeanQbe.T.Amd64.IselVec`, built atop the pure
`Float.Model` bridges in `LeanQbe.T.Amd64.IselVecF64Bridge`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std Kraken.X64
open scoped LeanQbe.T.Amd64.IselStep LeanQbe.T.BvHom

/-! ## 2. Single-instruction `Directive.FallsTo` lemmas and staging helpers -/

section StepLemmas

private theorem setWidth_512_128_64 (v : BitVec 64) :
    ((v.setWidth 128).setWidth 512).setWidth 64 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), BitVec.setWidth_eq]

private theorem replaceLow_64_setWidth (a : BitVec 128) (v : BitVec 64) :
    ((a.replaceLow v).setWidth 512).setWidth 64 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512)]
  exact setWidth_replaceLow (by decide) a v

local macro "prove_vsd_ft" : tactic => `(tactic| (
  intro _ _ _ _ _ hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg, AvxReg.base]
  simp only [RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl))

private theorem vaddsd_fallsTo (vd s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vaddsd (.xmm vd) (.xmm s1) (.avx (.xmm s2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 s1).setWidth 128).replaceLow
          (sseBinOp64 (· + ·) ((s.zmms.get512 s1).setWidth 64)
            ((s.zmms.get512 s2).setWidth 64)))) }) := by prove_vsd_ft

private theorem vsubsd_fallsTo (vd s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vsubsd (.xmm vd) (.xmm s1) (.avx (.xmm s2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 s1).setWidth 128).replaceLow
          (sseBinOp64 (· - ·) ((s.zmms.get512 s1).setWidth 64)
            ((s.zmms.get512 s2).setWidth 64)))) }) := by prove_vsd_ft

private theorem vmulsd_fallsTo (vd s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmulsd (.xmm vd) (.xmm s1) (.avx (.xmm s2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 s1).setWidth 128).replaceLow
          (sseBinOp64 (· * ·) ((s.zmms.get512 s1).setWidth 64)
            ((s.zmms.get512 s2).setWidth 64)))) }) := by prove_vsd_ft

private theorem vdivsd_fallsTo (vd s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vdivsd (.xmm vd) (.xmm s1) (.avx (.xmm s2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 s1).setWidth 128).replaceLow
          (sseBinOp64 (· / ·) ((s.zmms.get512 s1).setWidth 64)
            ((s.zmms.get512 s2).setWidth 64)))) }) := by prove_vsd_ft

private theorem vsqrtsd_fallsTo (vd s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vsqrtsd (.xmm vd) (.xmm s1) (.avx (.xmm s2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 s1).setWidth 128).replaceLow
          (sseSqrt64 ((s.zmms.get512 s2).setWidth 64))) ) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg, AvxReg.base]
  simp only [RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

private theorem vfmadd231sd_fallsTo (vd s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vfmadd231sd (.xmm vd) (.xmm s1) (.avx (.xmm s2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 vd).setWidth 128).replaceLow
          (sseFma231_64 ((s.zmms.get512 vd).setWidth 64)
            ((s.zmms.get512 s1).setWidth 64) ((s.zmms.get512 s2).setWidth 64))) ) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setAvxReg, AvxReg.base]
  simp only [RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

private theorem vucomisd_fallsTo (s1 s2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vucomisd (.xmm s1) (.avx (.xmm s2)))) s
      (fun s' => s' = { s with
        status := sseUcomisdFlags ((s.zmms.get512 s1).setWidth 64)
          ((s.zmms.get512 s2).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, AvxReg.base]
  simp only [RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

private theorem vcvtsi2sd32_fallsTo (vd s1 : RegMm) (rs : Reg64) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vcvtsi2sd .W32 (.xmm vd) (.xmm s1) (.reg (d rs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 s1).setWidth 128).replaceLow
          (sseCvtSi2Sd (n := .W32) ((s.regs.get64 rs).setWidth 32))) ) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, RegOrMem.interp, MachineData.setAvxReg, AvxReg.base, d]
  simp only [t_step_simp, RegZmms.get_eq_setWidth]
  exact hk _ rfl

private theorem vcvtsi2sd64_fallsTo (vd s1 : RegMm) (rs : Reg64) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vcvtsi2sd .W64 (.xmm vd) (.xmm s1) (.reg (q rs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (((s.zmms.get512 s1).setWidth 128).replaceLow
          (sseCvtSi2Sd (n := .W64) (s.regs.get64 rs))) ) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, RegOrMem.interp, MachineData.setAvxReg, AvxReg.base, q]
  simp only [t_step_simp, RegZmms.get_eq_setWidth]
  exact hk _ rfl

private theorem vcvttsd2si32_fallsTo (rd : Reg64) (src : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vcvttsd2si .W32 (d rd) (.avx (.xmm src)))) s
      (fun s' => s' = { s with regs := (s.regs.set64 rd
        ((sseCvtTsd2Si .W32 ((s.zmms.get512 src).setWidth 64)).setWidth 64) ) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setReg, AvxReg.base, d]
  simp only [t_step_simp, RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

private theorem vcvttsd2si64_fallsTo (rd : Reg64) (src : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vcvttsd2si .W64 (q rd) (.avx (.xmm src)))) s
      (fun s' => s' = { s with regs := (s.regs.set64 rd
        (sseCvtTsd2Si .W64 ((s.zmms.get512 src).setWidth 64)) ) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp64, MachineData.setReg, AvxReg.base, q]
  simp only [RegZmms.get_eq_setWidth, take_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

private theorem and64_reg_fallsTo (rd rs : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.and (.reg (q rd)) (.reg (q rs)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 rd (s.regs.get64 rd &&& s.regs.get64 rs)) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  intro _; exact hk _ ⟨rfl, rfl, rfl⟩

private theorem or64_reg_fallsTo (rd rs : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.or (.reg (q rd)) (.reg (q rs)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 rd (s.regs.get64 rd ||| s.regs.get64 rs)) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  intro _; exact hk _ ⟨rfl, rfl, rfl⟩

private theorem xor64_reg_fallsTo (rd rs : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.xor (.reg (q rd)) (.reg (q rs)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 rd (s.regs.get64 rd ^^^ s.regs.get64 rs)) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  intro _; exact hk _ ⟨rfl, rfl, rfl⟩

private theorem shr64_32_fallsTo (rd : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.shr (.reg (q rd)) (.imm8 (.int64 32)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 rd (s.regs.get64 rd >>> 32)) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  intro _ _; exact hk _ ⟨rfl, rfl, by rfl⟩

private theorem test8_self_fallsTo (rc : Reg64) (s : MachineData) :
    Directive.FallsTo (ins8 (.test (.reg (b8 rc)) (.reg (b8 rc)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ s'.regs = s.regs ∧
        CondCode.nz.interp s'.status = ((s.regs.get64 rc).setWidth 8 != 0#8)) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  intro _
  refine hk _ ⟨rfl, rfl, rfl, ?_⟩
  dsimp only [CondCode.interp, StatusFlags.from_result]
  simp [bne, BitVec.and_self]

private theorem cmov64_reg_fallsTo (cc : CondCode) (rd rs : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.cmovcc cc (q rd) (.reg (q rs)))) s
      (fun s' => s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        s'.regs = if cc.interp s.status then s.regs.set64 rd (s.regs.get64 rs) else s.regs) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp]
  split <;> exact hk _ ⟨rfl, rfl, rfl, by simp [*]⟩

private theorem x64StageF64_wp [Host] (tmp : RegMm) {pa : PArg Reg64 RegMm CondCode f64}
    {va : BitVec 64} {la : List Instr} {ra : RegMm} {s : MachineData}
    (hc : x64StageF64Ins tmp pa = some (la, ra))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hh : x64Mach.PArgHolds s f64 pa va) :
    (ra ≠ .mm14 ∧ ra ≠ .mm15 ∨ ra = tmp) ∧
    @Program.wp _ (emitClean la)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 ra).setWidth 64 = va)
      (fun _ _ => False) s := by
  cases pa with
  | gpr _ => cases hc
  | vec vr =>
    delta x64StageF64Ins at hc; dsimp (config := { zeta := false }) only at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    have hvr := ne_of_not_mem_x64VecScratch
      (hpaV vr (by dsimp only [pargVecs]; exact List.mem_cons_self))
    exact ⟨Or.inl hvr, Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, hh.2⟩⟩
  | imm ca =>
    delta x64StageF64Ins at hc; dsimp (config := { zeta := false }) only at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩; rcases hh with rfl
    refine ⟨Or.inr rfl, Program.wp.mono (x64Movi64_wp tmp ca s) ?_⟩
    rintro s' ⟨hd, hs, hg, hv, htmp⟩
    exact ⟨hd, hs, hg, hv, by rw [htmp, setWidth_512_128_64]⟩

private theorem x64LoadF64ToGpr_wp [Host] (rd : Reg64) {pa : PArg Reg64 RegMm CondCode f64}
    {va : BitVec 64} {la : List Instr} {s : MachineData}
    (hc : x64LoadF64ToGprIns rd pa = some la)
    (hh : x64Mach.PArgHolds s f64 pa va) :
    @Program.wp _ (emitClean la)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.zmms = s.zmms ∧
        s'.regs = s.regs.set64 rd va)
      (fun _ _ => False) s := by
  cases pa with
  | gpr _ => cases hc
  | vec vr =>
    delta x64LoadF64ToGprIns at hc; dsimp (config := { zeta := false }) only at hc
    simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    isel_steps
    exact ⟨rfl, rfl, rfl,
      by simpa [toBits, BitVec.setWidth_setWidth_of_le] using congrArg (s.regs.set64 rd) hh.2⟩
  | imm ca =>
    delta x64LoadF64ToGprIns at hc; dsimp (config := { zeta := false }) only at hc
    simp only [Option.some.injEq] at hc; subst hc; rcases hh with rfl
    simp only [emitClean_cons, emitClean_nil, x64MoviI]
    isel_steps
    exact ⟨rfl, rfl, rfl, rfl⟩

end StepLemmas

/-! ## 3. Complete `x64Vop` `FallsTo` specifications for scalar `f64` -/

section F64Specs

private theorem dif_neg_p {P : Prop} [inst : Decidable P] (hnp : ¬P) {α : Type}
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = e hnp := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp hnp

private theorem pargVecs_eq_vecs {t : Ty} (pa : PArg Reg64 RegMm CondCode t) :
    pargVecs pa = pa.vecs := by
  cases pa <;> rfl

private theorem setWidth_ofInt_le {m n : Nat} (h : n ≤ m) (z : Int) :
    (BitVec.ofInt m z).setWidth n = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hpow : 2 ^ m = 2 ^ n * 2 ^ (m - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
  have hpm : ((2 ^ m : Nat) : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos m))
  have hpn : ((2 ^ n : Nat) : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos n))
  have hdvd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ m : Nat) : Int) := by
    refine ⟨((2 ^ (m - n) : Nat) : Int), ?_⟩
    rw [← Int.natCast_mul, ← hpow]
  have hnn1 : 0 ≤ z % ((2 ^ m : Nat) : Int) := Int.emod_nonneg z hpm
  have hnn2 : 0 ≤ z % ((2 ^ n : Nat) : Int) := Int.emod_nonneg z hpn
  have heq : (z % ((2 ^ m : Nat) : Int)) % ((2 ^ n : Nat) : Int) = z % ((2 ^ n : Nat) : Int) :=
    Int.emod_emod_of_dvd z hdvd
  have hcast : (((z % ((2 ^ m : Nat) : Int)).toNat % 2 ^ n : Nat) : Int) =
      (((z % ((2 ^ n : Nat) : Int)).toNat : Nat) : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, heq, Int.toNat_of_nonneg hnn2]
  exact Int.ofNat.inj hcast

private theorem vecHolds_f64_of_setWidth {bv : BitVec 512} {v : BitVec 64}
    (h : bv.setWidth 64 = v) : VecHolds bv f64 v :=
  ⟨by decide, h⟩

private theorem x64EmitF64Bin_spec {h : Host} {k : Nat}
    {mk : RegMm → RegMm → RegMm → Instr}
    {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hmk : ∀ d s1 s2 st, Directive.FallsTo (.instr (mk d s1 s2)) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.xmm d)
        (((st.zmms.get512 s1).setWidth 128).replaceLow
          (f ((st.zmms.get512 s1).setWidth 64) ((st.zmms.get512 s2).setWidth 64)))) }))
    {vd : RegMm} {pa pb : PArg Reg64 RegMm CondCode f64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec 64} {P : Tup Val [f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BinIns vd pa pb mk = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (_hvd : vd ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hP : P (f va vb, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitF64BinIns] at hc
  peel1 hc => ⟨la, ra⟩ hla
  peel1 hc => ⟨lb, rb⟩ hlb
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨hra, hwa⟩ := x64StageF64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  apply vecFallsTo_of_wp
  rw [emitClean_append, emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr
          (by dsimp only [pargVecs]; exact List.mem_cons_self)))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := x64StageF64_wp .mm15 hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.append hwb ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
  refine Program.wp.mono (Directive.FallsTo.wp (hmk vd ra rb s2)) ?_
  rintro s' rfl
  have hra2 : (s2.zmms.get512 ra).setWidth 64 = va := by
    have hne15 : ra ≠ .mm15 := by rcases hra with ⟨_, h2⟩ | rfl; exact h2; decide
    rw [hv2 ra hne15, hra1]
  refine ⟨⟨⟨(f va vb, ()), hP, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd2.trans hd1⟩, ?_⟩
  · dsimp only [x64Mach]
    rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, hra2, hrb2]
  · refine vecFrame_upd
      (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
        (hg1 r (ne_of_not_mem_x64Scratch hr).1))
      (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hvr
        dsimp only
        rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hv2 vr hvr.2.2, hv1 vr hvr.2.1])
      (Or.inr (hs2.trans hs1))

public theorem x64EmitF64Add_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BinIns vd pa pb
      (fun d s1 s2 => x64Avx128I (.vaddsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hvd : vd ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : (OpCode.fadd f64).wp (va, vb, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  x64EmitF64Bin_spec vaddsd_fallsTo hc hpaV hvd hhold
    (sseBinOp64_add_wp va vb _ (by
      dsimp only [OpCode.wp, Ty.isFloatTree, liftFloatRel2, Fmt.format] at hwp
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hwp))

public theorem x64EmitF64Sub_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BinIns vd pa pb
      (fun d s1 s2 => x64Avx128I (.vsubsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hvd : vd ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : (OpCode.fsub f64).wp (va, vb, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  x64EmitF64Bin_spec vsubsd_fallsTo hc hpaV hvd hhold
    (sseBinOp64_sub_wp va vb _ (by
      dsimp only [OpCode.wp, Ty.isFloatTree, liftFloatRel2, Fmt.format] at hwp
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hwp))

public theorem x64EmitF64Mul_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BinIns vd pa pb
      (fun d s1 s2 => x64Avx128I (.vmulsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hvd : vd ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : (OpCode.fmul f64).wp (va, vb, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  x64EmitF64Bin_spec vmulsd_fallsTo hc hpaV hvd hhold
    (sseBinOp64_mul_wp va vb _ (by
      dsimp only [OpCode.wp, Ty.isFloatTree, liftFloatRel2, Fmt.format] at hwp
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hwp))

public theorem x64EmitF64Div_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BinIns vd pa pb
      (fun d s1 s2 => x64Avx128I (.vdivsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hvd : vd ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : (OpCode.fdiv f64).wp (va, vb, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  x64EmitF64Bin_spec vdivsd_fallsTo hc hpaV hvd hhold
    (sseBinOp64_div_wp va vb _ (by
      dsimp only [OpCode.wp, Ty.isFloatTree, liftFloatRel2, Fmt.format] at hwp
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hwp))

public theorem x64EmitF64Sqrt_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode f64} {la : List Instr} {ra : RegMm}
    {va : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hla : x64StageF64Ins .mm14 pa = some (la, ra))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64]) (pa, ()) (va, ()))
    (hwp : (OpCode.fsqrt f64).wp (va, ()) P) :
    x64Mach.FallsTo x64CondReads h k
      (emitClean (la ++ [x64Avx128I (.vsqrtsd (.xmm vd) (.xmm ra) (.avx (.xmm ra)))]))
      ([] ++ x64Scratch) ([vd] ++ x64VecScratch) maskNone s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hha, _⟩
  have ⟨_, hwa⟩ := x64StageF64_wp .mm14 hla
      (fun vr hr => hpaV vr
        (by simp only [tupArgVecs, tupFlatMap, List.append_nil, ← pargVecs_eq_vecs]; exact hr)) hha
  apply vecFallsTo_of_wp
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  refine Program.wp.mono (Directive.FallsTo.wp (vsqrtsd_fallsTo vd ra ra s1)) ?_
  rintro s' rfl
  refine ⟨⟨⟨(sseSqrt64 va, ()),
    sseSqrt64_wp va _ (by
      dsimp only [OpCode.wp, Ty.isFloatTree, liftFloatRel1, Fmt.format] at hwp
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hwp),
    .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd1⟩, ?_⟩
  · dsimp only [x64Mach]; rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, hra1]
  · refine vecFrame_upd (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hvr
        dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hv1 vr hvr.2.1])
      (Or.inr hs1)

private theorem saveAlias_wp [Host] (tmp vd r0 : RegMm) (v : BitVec 64) (s : MachineData)
    (htmp : tmp ≠ vd) (hr0 : (s.zmms.get512 r0).setWidth 64 = v) :
    (if r0 == vd then tmp else r0) ≠ vd ∧
    ((if r0 == vd then tmp else r0) = r0 ∨ (if r0 == vd then tmp else r0) = tmp) ∧
    @Program.wp _ (emitClean
        (if r0 == vd then [x64Avx128I (.vmovq (.xmm tmp) (.xmm vd))] else []))
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧ s'.regs = s.regs ∧
        (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s'.zmms.get512 (if r0 == vd then tmp else r0)).setWidth 64 = v)
      (fun _ _ => False) s := by
  by_cases heq : r0 = vd
  · subst heq
    simp only [regMm_beq_true rfl, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine ⟨htmp, Or.inr trivial, ?_⟩
    refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg tmp r0 s)) ?_
    rintro s' rfl
    exact ⟨rfl, rfl, rfl, fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _, by
      rw [RegZmms.get512_set_xmm_same, setWidth_512_128_64, hr0]⟩
  · simp only [regMm_beq_false heq, Bool.false_eq_true, ↓reduceIte, emitClean_nil]
    exact ⟨heq, Or.inl trivial, Program.wp_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, hr0⟩⟩

public theorem x64EmitF64Fma_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb pc : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va vb vc : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64FmaIns vd pa pb pc = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64, f64]) (pa, pb, pc, ()), vr ∉ x64VecScratch)
    (hvd : vd ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64, f64]) (pa, pb, pc, ()) (va, vb, vc, ()))
    (hwp : (OpCode.ffma f64).wp (va, vb, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitF64FmaIns] at hc
  peel1 hc => ⟨la, ra0⟩ hla
  peel1 hc => ⟨lb, rb0⟩ hlb
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _ | ⟨hhc, _⟩⟩⟩
  have hvd_ns := ne_of_not_mem_x64VecScratch hvd
  have ⟨hra0, hwa⟩ := x64StageF64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_3_1 pa pb pc vr hr)) hha
  have hP := sseFma231_64_wp va vb vc _ (by
    dsimp only [OpCode.wp, Ty.isFloatTree, liftFloatRel3, Fmt.format] at hwp
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hwp)
  have stageAB : @Program.wp h (emitClean (la ++ lb))
      (fun s2 => s2.dmem = s.dmem ∧ s2.status = s.status ∧
        (∀ r, r ≠ .r10 → s2.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ .mm14 → vr ≠ .mm15 → s2.zmms.get512 vr = s.zmms.get512 vr) ∧
        (s2.zmms.get512 ra0).setWidth 64 = va ∧ (s2.zmms.get512 rb0).setWidth 64 = vb)
      (fun _ _ => False) s := by
    rw [emitClean_append]
    refine Program.wp.append hwa ?_
    rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
    have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
      cases pb with
      | vec vr =>
        have hvr := ne_of_not_mem_x64VecScratch
          (hpaV vr (pargVecs_sub_3_2 pa (.vec vr) pc vr
            (by dsimp only [pargVecs]; exact List.mem_cons_self)))
        exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
      | imm _ => exact hhb
      | gpr _ => cases hhb
    have ⟨_, hwb⟩ := x64StageF64_wp .mm15 hlb
      (fun vr hr => hpaV vr (pargVecs_sub_3_2 pa pb pc vr hr)) hhb1
    refine Program.wp.mono hwb ?_
    rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
    have hne15 : ra0 ≠ .mm15 := by rcases hra0 with ⟨_, h2⟩ | rfl; exact h2; decide
    exact ⟨hd2.trans hd1, hs2.trans hs1,
      fun r hr => (hg2 r hr).trans (hg1 r hr),
      fun vr h14 h15 => (hv2 vr h15).trans (hv1 vr h14),
      by rw [hv2 ra0 hne15, hra1], hrb2⟩
  have finishFmaLoad (lLoad : List Instr)
      (hLoad : ∀ s4 : MachineData,
        (∀ r, r ≠ .r10 → s4.regs.get64 r = s.regs.get64 r) →
        (∀ vr, vr ≠ .mm14 → vr ≠ .mm15 → s4.zmms.get512 vr = s.zmms.get512 vr) →
        @Program.wp h (emitClean lLoad)
          (fun s5 => s5.dmem = s4.dmem ∧ s5.status = s4.status ∧
            (∀ r, r ≠ .r10 → s5.regs.get64 r = s4.regs.get64 r) ∧
            (∀ vr, vr ≠ vd → s5.zmms.get512 vr = s4.zmms.get512 vr) ∧
            (s5.zmms.get512 vd).setWidth 64 = vc)
          (fun _ _ => False) s4)
      (hrb0_fn : rb0 ≠ .mm14)
      (hc_eq : c = la ++ lb ++
        (if ra0 == vd then [x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))] else []) ++
        (if rb0 == vd then [x64Avx128I (.vmovq (.xmm .mm15) (.xmm vd))] else []) ++
        lLoad ++ [x64Avx128I (.vfmadd231sd (.xmm vd)
          (.xmm (if ra0 == vd then .mm14 else ra0))
          (.avx (.xmm (if rb0 == vd then .mm15 else rb0))))])
      (hcl : clob = maskNone) :
      x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
        ([vd] ++ x64VecScratch) clob s
        (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
    subst hc_eq hcl
    apply vecFallsTo_of_wp
    let sa := if ra0 == vd then [x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))] else []
    let sb := if rb0 == vd then [x64Avx128I (.vmovq (.xmm .mm15) (.xmm vd))] else []
    change @Program.wp h (emitClean ((la ++ lb) ++ sa ++ sb ++ lLoad ++
      [x64Avx128I (.vfmadd231sd (.xmm vd)
        (.xmm (if ra0 == vd then .mm14 else ra0))
        (.avx (.xmm (if rb0 == vd then .mm15 else rb0))))])) _ _ s
    rw [List.append_assoc (la ++ lb), List.append_assoc (la ++ lb), List.append_assoc (la ++ lb),
      emitClean_append]
    refine Program.wp.append stageAB ?_
    rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
    have ⟨hna, hra_or, hsa⟩ := saveAlias_wp .mm14 vd ra0 va s2 hvd_ns.1.symm hra2
    rw [List.append_assoc sa, List.append_assoc sa, emitClean_append]
    refine Program.wp.append hsa ?_
    rintro s3 ⟨hd3, hs3, hg3, hv3, hra3⟩
    have hrb3 : (s3.zmms.get512 rb0).setWidth 64 = vb := by rw [hv3 rb0 hrb0_fn, hrb2]
    have ⟨hnb, _, hsb⟩ := saveAlias_wp .mm15 vd rb0 vb s3 hvd_ns.2.symm hrb3
    rw [List.append_assoc sb, emitClean_append]; refine Program.wp.append hsb ?_
    rintro s4 ⟨hd4, hs4, hg4, hv4, hrb4⟩
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine Program.wp.append (hLoad s4 (fun r hr => by rw [hg4, hg3]; exact hg2 r hr)
      (fun vr h14 h15 => by rw [hv4 vr h15, hv3 vr h14]; exact hv2 vr h14 h15)) ?_
    rintro s5 ⟨hd5, hs5, hg5, hv5, hvd5⟩
    refine x64_wp_step_last (vfmadd231sd_fallsTo vd _ _ s5) ?_
    rintro s' rfl
    have hra_ne15 : (if ra0 == vd then RegMm.mm14 else ra0) ≠ .mm15 := by
      rcases hra_or with h | h
      · rw [h]; rcases hra0 with ⟨_, h2⟩ | rfl; exact h2; decide
      · rw [h]; decide
    refine ⟨⟨⟨(sseFma231_64 vc va vb, ()), hP, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩,
      hd5.trans (hd4.trans (hd3.trans hd2))⟩, ?_⟩
    · dsimp only [x64Mach]
      rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, hvd5,
        hv5 _ hna, hv5 _ hnb, hv4 _ hra_ne15, hra3, hrb4]
    · refine vecFrame_upd
        (fun r hr => by
          have hr10 := (ne_of_not_mem_x64Scratch hr).1
          rw [hg5 r hr10, hg4, hg3]; exact hg2 r hr10)
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hv5 vr hvr.1,
            hv4 vr hvr.2.2, hv3 vr hvr.2.1, hv2 vr hvr.2.1 hvr.2.2])
        (Or.inr (hs5.trans (hs4.trans (hs3.trans hs2))))
  have hrb0 : rb0 ≠ .mm14 := by
    cases pb with
    | vec vr =>
      delta x64StageF64Ins at hlb; dsimp (config := { zeta := false }) only at hlb
      rcases Prod.mk.inj (Option.some.inj hlb) with ⟨_, rfl⟩
      exact (ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_3_2 pa (.vec vr) pc vr
          (by dsimp only [pargVecs]; exact List.mem_cons_self)))).1
    | imm _ =>
      delta x64StageF64Ins at hlb; dsimp (config := { zeta := false }) only at hlb
      rcases Prod.mk.inj (Option.some.inj hlb) with ⟨_, rfl⟩; decide
    | gpr _ => cases hlb
  cases pc with
  | gpr _ => cases hc
  | vec rvc =>
    have hrvc := ne_of_not_mem_x64VecScratch
      (hpaV rvc (pargVecs_sub_3_3 pa pb (.vec rvc) rvc
        (by dsimp only [pargVecs]; exact List.mem_cons_self)))
    by_cases hcv : rvc = vd
    · subst hcv
      simp only [regMm_beq_true rfl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine Program.wp.append stageAB ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      refine x64_wp_step_last (vfmadd231sd_fallsTo rvc ra0 rb0 s2) ?_
      rintro s' rfl
      refine ⟨⟨⟨(sseFma231_64 vc va vb, ()), hP,
        .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd2⟩, ?_⟩
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, hv2 rvc hvd_ns.1 hvd_ns.2,
          hhc.2, hra2, hrb2]; rfl
      · refine vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hv2 vr hvr.2.1 hvr.2.2])
          (Or.inr hs2)
    · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨hc_eq, hcl_eq⟩
      exact finishFmaLoad [x64Avx128I (.vmovq (.xmm vd) (.xmm rvc))]
        (fun s4 _ hv4s => by
          simp only [emitClean_cons, emitClean_nil]
          refine x64_wp_step_last (IselStep.fallsTo_vmovq_reg vd rvc s4) ?_
          rintro _ rfl
          exact ⟨rfl, rfl, fun _ _ => rfl,
            fun vr hvr => RegZmms.get512_set_xmm_of_ne _ hvr.symm _,
            by rw [RegZmms.get512_set_xmm_same, setWidth_512_128_64, hv4s rvc hrvc.1 hrvc.2];
               exact hhc.2⟩)
        hrb0 (by cases h1 : ra0 == vd <;> cases h2 : rb0 == vd <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hc_eq ⊢ <;>
          exact hc_eq.symm)
        hcl_eq.symm
  | imm cc =>
    rcases hhc with rfl
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨hc_eq, hcl_eq⟩
    exact finishFmaLoad (x64Movi64Ins vd cc)
      (fun s4 _ _ => Program.wp.mono (x64Movi64_wp vd cc s4) fun _ ⟨hd, hs, hg, hv, hvd⟩ =>
        ⟨hd, hs, hg, hv, by rw [hvd, setWidth_512_128_64]⟩)
      hrb0 (by cases h1 : ra0 == vd <;> cases h2 : rb0 == vd <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hc_eq ⊢ <;>
        exact hc_eq.symm)
      hcl_eq.symm

private theorem vpcmpeqd128_self_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpcmpeq .W32 (.avx (.xmm vd)) (.avx (.xmm vd))
      (.avx (.xmm vd)))) s
      (fun s' => s' = { s with zmms := s.zmms.set (.xmm vd) (BitVec.allOnes 128) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg,
    Width.toLaneWidth]
  erw [packedBinOp32_cmpeq_self (w := .W128)]; exact hk _ rfl

private theorem vpsrlq128_1_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpsrl .W64 (.avx (.xmm vd)) (.avx (.xmm vd))
      (.imm8 (.int64 1)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        ((s.zmms.get (.xmm vd)).mapLanes (simdW := .W128) .W64
          (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
            x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, ConstExpr.interp!, Width.toLaneWidth, Width.bits]; exact hk _ rfl

private theorem vpsllq128_63_fallsTo (vd : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpsll .W64 (.avx (.xmm vd)) (.avx (.xmm vd))
      (.imm8 (.int64 63)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        ((s.zmms.get (.xmm vd)).mapLanes (simdW := .W128) .W64
          (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
            x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, ConstExpr.interp!, Width.toLaneWidth, Width.bits]; exact hk _ rfl

private theorem vpand128_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpand (.avx (.xmm vd)) (.avx (.xmm r1)) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (s.zmms.get (.xmm r1) &&& s.zmms.get (.xmm r2))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg]; exact hk _ rfl

private theorem vpxor128_fallsTo (vd r1 r2 : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vpxor (.avx (.xmm vd)) (.avx (.xmm r1)) (.avx (.xmm r2)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (s.zmms.get (.xmm r1) ^^^ s.zmms.get (.xmm r2))) }) := by
  intro _ p next jmp Q hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg]; exact hk _ rfl

public theorem x64EmitF64BitUnary_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode f64} {isAbs : Bool} {c : List Instr} {clob : FlagMask}
    {va : BitVec 64} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64BitUnaryIns vd pa isAbs = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64]) (pa, ()) (va, ()))
    (hwp : (if isAbs then (OpCode.fabs f64).wp (va, ()) P else (OpCode.fneg f64).wp (va, ()) P)) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitF64BitUnaryIns] at hc
  peel1 hc => pr hla
  rcases pr with ⟨la, ra⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _⟩
  have ⟨hra, hwa⟩ := x64StageF64_wp .mm14 hla
    (fun vr hr => hpaV vr
      (by simp only [tupArgVecs, tupFlatMap, List.append_nil, ← pargVecs_eq_vecs]; exact hr)) hha
  have hne15 : ra ≠ .mm15 := by rcases hra with ⟨_, h2⟩ | rfl; exact h2; decide
  apply vecFallsTo_of_wp
  rw [emitClean_append]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  simp only [emitClean_cons, emitClean_nil]
  refine x64_wp_step_dir (vpcmpeqd128_self_fallsTo .mm15 s1) ?_
  rintro s2 rfl
  let res : BitVec 64 := if isAbs then va &&& ~~~(1#64 <<< 63) else va ^^^ (1#64 <<< 63)
  have hwp0 : P (res, ()) := by
    cases isAbs <;> (dsimp only [res, OpCode.wp, lift1] at hwp ⊢; exact hwp)
  have htail : @Program.wp h
      [.instr (if isAbs then x64Avx128I (.vpsrl .W64 (.avx (.xmm .mm15)) (.avx (.xmm .mm15))
          (.imm8 (.int64 1)))
        else x64Avx128I (.vpsll .W64 (.avx (.xmm .mm15)) (.avx (.xmm .mm15)) (.imm8 (.int64 63)))),
       .instr (if isAbs
         then x64Avx128I (.vpand (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm .mm15)))
        else x64Avx128I (.vpxor (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm .mm15))))]
      (fun s' => s'.dmem = s1.dmem ∧ s'.status = s1.status ∧ s'.regs = s1.regs ∧
        (∀ vr, vr ≠ vd → vr ≠ .mm15 → s'.zmms.get512 vr = s1.zmms.get512 vr) ∧
        (s'.zmms.get512 vd).setWidth 64 = res)
      (fun _ _ => False) { s1 with zmms := s1.zmms.set (.xmm .mm15) (BitVec.allOnes 128) } := by
    cases isAbs
    · refine x64_wp_step_dir (vpsllq128_63_fallsTo .mm15 _) ?_; rintro _ rfl
      refine x64_wp_step_last (vpxor128_fallsTo vd ra .mm15 _) ?_; rintro _ rfl
      refine ⟨rfl, rfl, rfl, fun vr hvd' h15 => ?_, ?_⟩
      · dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ hvd'.symm,
          RegZmms.get512_set_xmm_of_ne _ h15.symm, RegZmms.get512_set_xmm_of_ne _ h15.symm]
      · dsimp only [res]
        rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
          BitVec.setWidth_xor]
        simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
        rw [RegZmms.get512_set_xmm_of_ne _ hne15.symm, RegZmms.get512_set_xmm_of_ne _ hne15.symm,
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), hra1,
          RegZmms.get512_set_xmm_same, RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq]
        have hmask : BitVec.setWidth 64
            (BitVec.mapLanes (simdW := .W128) .W64
              (fun x => if ((Int64.toBitVec 63).take 8).toNat < 64 then
                x <<< ((Int64.toBitVec 63).take 8).toNat else 0#64)
              (BitVec.allOnes 128)) = 1#64 <<< 63 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hi128 : i < 128 := by omega
          rw [BitVec.getLsbD_setWidth,
            getLsbD_mapLanes (simdW := .W128) .W64 _ _ (by decide) i hi128]
          have hdiv : i / 64 = 0 := Nat.div_eq_of_lt hi
          have hmod : i % 64 = i := Nat.mod_eq_of_lt hi
          have hlane : (BitVec.allOnes 128).lane 64 0 = BitVec.allOnes 64 := by
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            have h128 : j < 128 := by omega
            simp only [BitVec.lane, Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_extractLsb',
              BitVec.getLsbD_allOnes, hj, h128, decide_true, Bool.true_and]
          rw [hdiv, hmod, hlane]
          simp only [hi, decide_true, Bool.true_and]
          rfl
        erw [hmask]; rfl
    · refine x64_wp_step_dir (vpsrlq128_1_fallsTo .mm15 _) ?_; rintro _ rfl
      refine x64_wp_step_last (vpand128_fallsTo vd ra .mm15 _) ?_; rintro _ rfl
      refine ⟨rfl, rfl, rfl, fun vr hvd' h15 => ?_, ?_⟩
      · dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ hvd'.symm,
          RegZmms.get512_set_xmm_of_ne _ h15.symm, RegZmms.get512_set_xmm_of_ne _ h15.symm]
      · dsimp only [res]
        rw [RegZmms.get512_set_xmm_same, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 512),
          BitVec.setWidth_and]
        simp only [RegZmms.get_eq_setWidth, AvxReg.base, AvxWidth.bits]
        rw [RegZmms.get512_set_xmm_of_ne _ hne15.symm, RegZmms.get512_set_xmm_of_ne _ hne15.symm,
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128), hra1,
          RegZmms.get512_set_xmm_same, RegZmms.get512_set_xmm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq,
          BitVec.setWidth_setWidth_of_le _ (by decide : 128 ≤ 512), BitVec.setWidth_eq]
        have hmask : BitVec.setWidth 64
            (BitVec.mapLanes (simdW := .W128) .W64
              (fun x => if ((Int64.toBitVec 1).take 8).toNat < 64 then
                x >>> ((Int64.toBitVec 1).take 8).toNat else 0#64)
              (BitVec.allOnes 128)) = ~~~(1#64 <<< 63) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hi128 : i < 128 := by omega
          rw [BitVec.getLsbD_setWidth,
            getLsbD_mapLanes (simdW := .W128) .W64 _ _ (by decide) i hi128]
          have hdiv : i / 64 = 0 := Nat.div_eq_of_lt hi
          have hmod : i % 64 = i := Nat.mod_eq_of_lt hi
          have hlane : (BitVec.allOnes 128).lane 64 0 = BitVec.allOnes 64 := by
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            have h128 : j < 128 := by omega
            simp only [BitVec.lane, Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_extractLsb',
              BitVec.getLsbD_allOnes, hj, h128, decide_true, Bool.true_and]
          rw [hdiv, hmod, hlane]
          simp only [hi, decide_true, Bool.true_and]
          rfl
        erw [hmask]; rfl
  refine Program.wp.mono htail ?_
  rintro s' ⟨hd', hs', hg', hv', hvd'⟩
  exact ⟨⟨⟨(res, ()), hwp0, .cons (vecHolds_f64_of_setWidth hvd') .nil⟩, hd'.trans hd1⟩,
    vecFrame_upd (fun r hr => by rw [hg']; exact hg1 r (ne_of_not_mem_x64Scratch hr).1)
      (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hvr
        rw [hv' vr hvr.1 hvr.2.2, hv1 vr hvr.2.1])
      (Or.inr (hs'.trans hs1))⟩

private theorem bool_and_bitvec_setWidth8 (b1 b2 : Bool) :
    ((BitVec.ofNat 64 b1.toNat &&& BitVec.ofNat 64 b2.toNat).setWidth 8) =
      BitVec.ofNat 8 (b1 && b2).toNat := by
  cases b1 <;> cases b2 <;> decide

private theorem bool_or_bitvec_setWidth8 (b1 b2 : Bool) :
    ((BitVec.ofNat 64 b1.toNat ||| BitVec.ofNat 64 b2.toNat).setWidth 8) =
      BitVec.ofNat 8 (b1 || b2).toNat := by
  cases b1 <;> cases b2 <;> decide

private theorem setWidth8_setcc_zext (b : Bool) (r0 : BitVec 64) :
    ((r0.replaceLow (BitVec.ofNat 8 b.toNat)).setWidth 8).setWidth 64 =
      BitVec.ofNat 64 b.toNat := by
  rw [setWidth_replaceLow (by decide) r0 _]
  cases b <;> rfl

private def x64F64CmpGprTail (o : FCmpOp) (rd : Reg64) (ra rb : RegMm) : List Instr :=
  let ucomi (s1 s2 : RegMm) := x64Avx128I (.vucomisd (.xmm s1) (.avx (.xmm s2)))
  match o with
  | .gt  => [ucomi ra rb, ins8I (.setcc .a (.reg (b8 rd)))]
  | .ge  => [ucomi ra rb, ins8I (.setcc .nc (.reg (b8 rd)))]
  | .lt  => [ucomi rb ra, ins8I (.setcc .a (.reg (b8 rd)))]
  | .le  => [ucomi rb ra, ins8I (.setcc .nc (.reg (b8 rd)))]
  | .ord => [ucomi ra rb, ins8I (.setcc .np (.reg (b8 rd)))]
  | .uno => [ucomi ra rb, ins8I (.setcc .p (.reg (b8 rd)))]
  | .eq  =>
    [ ucomi ra rb, ins8I (.setcc .z (.reg (b8 .r10)))
    , ins32I (.movzx (.reg (d .r10)) (.reg (b8 .r10)))
    , ins8I (.setcc .np (.reg (b8 .r11)))
    , ins32I (.movzx (.reg (d .r11)) (.reg (b8 .r11)))
    , insI (.and (.reg (q .r10)) (.reg (q .r11))), insI (.mov (.reg (q rd)) (.reg (q .r10))) ]
  | .ne  =>
    [ ucomi ra rb, ins8I (.setcc .nz (.reg (b8 .r10)))
    , ins32I (.movzx (.reg (d .r10)) (.reg (b8 .r10)))
    , ins8I (.setcc .p (.reg (b8 .r11)))
    , ins32I (.movzx (.reg (d .r11)) (.reg (b8 .r11)))
    , insI (.or (.reg (q .r10)) (.reg (q .r11))), insI (.mov (.reg (q rd)) (.reg (q .r10))) ]

public theorem x64EmitF64Cmp_spec {h : Host} {k : Nat} (o : FCmpOp)
    {pa pb : PArg Reg64 RegMm CondCode f64} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec 64} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64CmpIns o pa pb pd = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64, f64]) (pa, pb, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64, f64]) (pa, pb, ()) (va, vb, ()))
    (hwp : (OpCode.fcmp o f64 .bool rfl).wp (va, vb, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c)
      (tupDstGprs (ts := [.bool]) (pd, ()) ++ x64Scratch)
      (tupDstVecs (ts := [.bool]) (pd, ()) ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [.bool]) (pd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have hP : P (fcmpLeaf o .d va vb, ()) := hwp
  have huc := ucomisd_cond_eq va vb
  have stage2 : ∀ {la lb : List Instr} {ra rb : RegMm},
      x64StageF64Ins .mm14 pa = some (la, ra) → x64StageF64Ins .mm15 pb = some (lb, rb) →
      @Program.wp h (emitClean (la ++ lb))
        (fun s2 => s2.dmem = s.dmem ∧
          (∀ r, r ≠ .r10 → s2.regs.get64 r = s.regs.get64 r) ∧
          (∀ vr, vr ≠ .mm14 → vr ≠ .mm15 → s2.zmms.get512 vr = s.zmms.get512 vr) ∧
          (s2.zmms.get512 ra).setWidth 64 = va ∧ (s2.zmms.get512 rb).setWidth 64 = vb)
        (fun _ _ => False) s := by
    intro la lb ra rb hla hlb
    have ⟨hra, hwa⟩ := x64StageF64_wp .mm14 hla
      (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
    rw [emitClean_append]
    refine Program.wp.append hwa ?_
    rintro s1 ⟨hd1, _, hg1, hv1, hra1⟩
    have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
      cases pb with
      | vec vr =>
        have hvr := ne_of_not_mem_x64VecScratch
          (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr
            (by dsimp only [pargVecs]; exact List.mem_cons_self)))
        exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
      | imm _ => exact hhb
      | gpr _ => cases hhb
    have ⟨_, hwb⟩ := x64StageF64_wp .mm15 hlb
      (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
    refine Program.wp.mono hwb ?_
    rintro s2 ⟨hd2, _, hg2, hv2, hrb2⟩
    have hne15 : ra ≠ .mm15 := by rcases hra with ⟨_, h2⟩ | rfl; exact h2; decide
    exact ⟨hd2.trans hd1, fun r hr => (hg2 r hr).trans (hg1 r hr),
      fun vr h14 h15 => (hv2 vr h15).trans (hv1 vr h14), by rw [hv2 ra hne15, hra1], hrb2⟩
  cases pd with
  | vec _ => cases hc
  | gpr rd =>
    have hconst_or : (∃ ca cb, pa = .imm ca ∧ pb = .imm cb ∧
        c = [x64MoviI rd (BitVec.ofNat 64 (fcmpLeaf o .d ca cb).toNat)] ∧ clob = maskNone) ∨
        (∃ la lb ra rb, x64StageF64Ins .mm14 pa = some (la, ra) ∧
          x64StageF64Ins .mm15 pb = some (lb, rb) ∧ clob = maskAll ∧
          c = la ++ lb ++ x64F64CmpGprTail o rd ra rb) := by
      cases pa with
      | gpr _ => cases pb <;> cases hc
      | vec v1 =>
        cases pb with
        | gpr _ => cases hc
        | vec v2 =>
          delta x64EmitF64CmpIns x64StageF64Ins at hc
          dsimp (config := { zeta := false }) only [bind, Option.bind] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨hcEq, rfl⟩
          exact Or.inr ⟨[], [], v1, v2, rfl, rfl, rfl, by rw [← hcEq]; cases o <;> rfl⟩
        | imm cb =>
          delta x64EmitF64CmpIns x64StageF64Ins at hc
          dsimp (config := { zeta := false }) only [bind, Option.bind] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨hcEq, rfl⟩
          exact Or.inr ⟨[], x64Movi64Ins .mm15 cb, v1, .mm15, rfl, rfl, rfl,
            by rw [← hcEq]; cases o <;> rfl⟩
      | imm ca =>
        cases pb with
        | gpr _ => cases hc
        | vec v2 =>
          delta x64EmitF64CmpIns x64StageF64Ins at hc
          dsimp (config := { zeta := false }) only [bind, Option.bind] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨hcEq, rfl⟩
          exact Or.inr ⟨x64Movi64Ins .mm14 ca, [], .mm14, v2, rfl, rfl, rfl,
            by rw [← hcEq]; cases o <;> rfl⟩
        | imm cb =>
          delta x64EmitF64CmpIns at hc; dsimp (config := { zeta := false }) only at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact Or.inl ⟨ca, cb, rfl, rfl, rfl, rfl⟩
    rcases hconst_or with
      ⟨ca, cb, rfl, rfl, rfl, rfl⟩ | ⟨la, lb, ra, rb, hla, hlb, rfl, rfl⟩
    · rcases hha with rfl; rcases hhb with rfl
      apply vecFallsTo_of_wp
      simp only [emitClean_cons, emitClean_nil, x64MoviI]
      isel_steps
      refine ⟨⟨⟨(fcmpLeaf o .d ca cb, ()), hP, .cons ?_ .nil⟩, rfl⟩,
        vecFrame_upd (fun r hr => by
          simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.cons_append, List.nil_append,
            List.mem_cons, not_or] at hr
          exact Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1)) (fun _ _ => rfl) (Or.inr rfl)⟩
      dsimp only [x64Mach, Machine.PDstHolds, GprHolds]
      rw [Reg64s.get64_set64_same]; cases fcmpLeaf o .d ca cb <;> decide
    · apply vecFallsTo_of_wp
      rw [emitClean_append]
      refine Program.wp.append (stage2 hla hlb) ?_
      rintro s2 ⟨hd2, hg2, hv2, hra2, hrb2⟩
      have finishSimple : ∀ (s1 s2r : RegMm) (cc : CondCode)
          (hcond : cc.interp (sseUcomisdFlags ((s2.zmms.get512 s1).setWidth 64)
            ((s2.zmms.get512 s2r).setWidth 64)) = fcmpLeaf o .d va vb),
          @Program.wp h
            (emitClean [x64Avx128I (.vucomisd (.xmm s1) (.avx (.xmm s2r))),
              ins8I (.setcc cc (.reg (b8 rd)))])
            (fun s' => ((∃ rvs, P rvs ∧
                TRel (x64Mach.PDstHolds s') (as := [.bool]) (.gpr rd, ()) rvs) ∧
              x64Mach.mem s' = x64Mach.mem s) ∧
              x64Mach.Frame x64CondReads s s'
                (tupDstGprs (ts := [.bool])
                  ((.gpr rd, ()) : Tup (PDst Reg64 RegMm CondCode) [.bool]) ++ x64Scratch)
                (tupDstVecs (ts := [.bool])
                  ((.gpr rd, ()) : Tup (PDst Reg64 RegMm CondCode) [.bool]) ++ x64VecScratch)
                maskAll)
            (fun _ _ => False) s2 := by
        intro s1 s2r cc hcond
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (vucomisd_fallsTo s1 s2r s2)) ?_
        rintro s3 rfl
        refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_setcc _ cc rd)) ?_
        rintro s' rfl
        refine ⟨⟨⟨(fcmpLeaf o .d va vb, ()), hP, .cons ?_ .nil⟩, hd2⟩,
          vecFrame_upd (fun r hr => by
            simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.cons_append, List.nil_append,
              x64Scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            dsimp only; rw [Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1)]; exact hg2 r hr.2.1)
            (fun vr hvr => by
              simp only [tupDstVecs, tupFlatMap, PDst.vecs, List.nil_append, x64VecScratch,
                List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
              exact hv2 vr hvr.1 hvr.2) (Or.inl rfl)⟩
        dsimp only [x64Mach, Machine.PDstHolds, GprHolds]
        rw [Reg64s.get64_set64_same, setWidth_replaceLow (by decide) _ _, hcond]
      have finishEqNe : ∀ (c1 c2 : CondCode) (combI : Instr)
          (bComb : Bool → Bool → Bool) (bvComb : BitVec 64 → BitVec 64 → BitVec 64)
          (hCombFt : ∀ s7 : MachineData, Directive.FallsTo (.instr combI) s7
            (fun s8 => s8.dmem = s7.dmem ∧ s8.zmms = s7.zmms ∧
              s8.regs = s7.regs.set64 .r10 (bvComb (s7.regs.get64 .r10) (s7.regs.get64 .r11))))
          (hBvB : ∀ b1 b2 : Bool,
            (bvComb (BitVec.ofNat 64 b1.toNat) (BitVec.ofNat 64 b2.toNat)).setWidth 8 =
              BitVec.ofNat 8 (bComb b1 b2).toNat)
          (hLeaf : bComb (c1.interp (sseUcomisdFlags va vb)) (c2.interp (sseUcomisdFlags va vb)) =
            fcmpLeaf o .d va vb),
          @Program.wp h
            (emitClean [x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb))),
              ins8I (.setcc c1 (.reg (b8 .r10))),
              ins32I (.movzx (.reg (d .r10)) (.reg (b8 .r10))),
              ins8I (.setcc c2 (.reg (b8 .r11))),
              ins32I (.movzx (.reg (d .r11)) (.reg (b8 .r11))),
              combI, insI (.mov (.reg (q rd)) (.reg (q .r10)))])
            (fun s' => ((∃ rvs, P rvs ∧
                TRel (x64Mach.PDstHolds s') (as := [.bool]) (.gpr rd, ()) rvs) ∧
              x64Mach.mem s' = x64Mach.mem s) ∧
              x64Mach.Frame x64CondReads s s'
                (tupDstGprs (ts := [.bool])
                  ((.gpr rd, ()) : Tup (PDst Reg64 RegMm CondCode) [.bool]) ++ x64Scratch)
                (tupDstVecs (ts := [.bool])
                  ((.gpr rd, ()) : Tup (PDst Reg64 RegMm CondCode) [.bool]) ++ x64VecScratch)
                maskAll)
            (fun _ _ => False) s2 := by
        intro c1 c2 combI bComb bvComb hCombFt hBvB hLeaf
        simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_dir (vucomisd_fallsTo ra rb s2) ?_; rintro _ rfl
        refine x64_wp_step_dir (IselStep.fallsTo_setcc _ c1 .r10) ?_; rintro _ rfl
        refine x64_wp_step_dir (IselStep.fallsTo_movzx8 _ .r10 .r10) ?_; rintro _ rfl
        refine x64_wp_step_dir (IselStep.fallsTo_setcc _ c2 .r11) ?_; rintro _ rfl
        refine x64_wp_step_dir (IselStep.fallsTo_movzx8 _ .r11 .r11) ?_; rintro _ rfl
        refine x64_wp_step_dir (hCombFt _) ?_; rintro s8 ⟨hd8, hz8, hg8⟩
        refine x64_wp_step_last (IselStep.fallsTo_mov64 s8 rd .r10) ?_; rintro s' rfl
        have hr10 : s8.regs.get64 .r10 =
            bvComb (BitVec.ofNat 64 (c1.interp (sseUcomisdFlags va vb)).toNat)
              (BitVec.ofNat 64 (c2.interp (sseUcomisdFlags va vb)).toNat) := by
          rw [hg8, Reg64s.get64_set64_same]; dsimp only
          rw [Reg64s.get64_set64_of_ne _ _ _ _ (by decide : Reg64.r11 ≠ .r10),
            Reg64s.get64_set64_of_ne _ _ _ _ (by decide : Reg64.r11 ≠ .r10),
            Reg64s.get64_set64_same, Reg64s.get64_set64_same,
            Reg64s.get64_set64_same, Reg64s.get64_set64_same,
            hra2, hrb2, setWidth8_setcc_zext, setWidth8_setcc_zext]
        refine ⟨⟨⟨(fcmpLeaf o .d va vb, ()), hP, .cons ?_ .nil⟩, hd8.trans hd2⟩,
          vecFrame_upd (fun r hr => by
            simp only [tupDstGprs, tupFlatMap, PDst.gprs, List.cons_append, List.nil_append,
              x64Scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            dsimp only; rw [Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1), hg8,
              Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.1)]; dsimp only; rw [
              Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.2),
              Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.2),
              Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.1),
              Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.1)]
            exact hg2 r hr.2.1)
            (fun vr hvr => by
              simp only [tupDstVecs, tupFlatMap, PDst.vecs, List.nil_append, x64VecScratch,
                List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
              rw [hz8]; exact hv2 vr hvr.1 hvr.2) (Or.inl rfl)⟩
        dsimp only [x64Mach, Machine.PDstHolds, GprHolds]
        rw [Reg64s.get64_set64_same, hr10, hBvB, hLeaf]
      cases o with
      | gt  => exact finishSimple ra rb .a  (by rw [hra2, hrb2]; exact huc.1)
      | ge  => exact finishSimple ra rb .nc (by rw [hra2, hrb2]; exact huc.2.1)
      | lt  => exact finishSimple rb ra .a  (by rw [hra2, hrb2]; exact huc.2.2.1)
      | le  => exact finishSimple rb ra .nc (by rw [hra2, hrb2]; exact huc.2.2.2.1)
      | ord => exact finishSimple ra rb .np (by rw [hra2, hrb2]; exact huc.2.2.2.2.1)
      | uno => exact finishSimple ra rb .p  (by rw [hra2, hrb2]; exact huc.2.2.2.2.2.1)
      | eq  => exact finishEqNe .z .np (insI (.and (.reg (q .r10)) (.reg (q .r11))))
                (· && ·) (· &&& ·) (and64_reg_fallsTo .r10 .r11)
                bool_and_bitvec_setWidth8 huc.2.2.2.2.2.2.1
      | ne  => exact finishEqNe .nz .p (insI (.or (.reg (q .r10)) (.reg (q .r11))))
                (· || ·) (· ||| ·) (or64_reg_fallsTo .r10 .r11)
                bool_or_bitvec_setWidth8 huc.2.2.2.2.2.2.2
  | flag cc =>
    delta x64EmitF64CmpIns at hc; dsimp (config := { zeta := false }) only at hc
    peel1 hc => ⟨la, ra⟩ hla
    peel1 hc => ⟨lb, rb⟩ hlb
    have finishFlag : ∀ (swap : Bool),
        c = la ++ lb ++ [x64Avx128I (.vucomisd (.xmm (if swap then rb else ra))
          (.avx (.xmm (if swap then ra else rb))))] →
        clob = maskAll →
        cc.interp (sseUcomisdFlags (if swap then vb else va) (if swap then va else vb)) =
          fcmpLeaf o .d va vb →
        x64Mach.FallsTo x64CondReads h k (emitClean c)
          (tupDstGprs (ts := [.bool])
            ((.flag cc, ()) : Tup (PDst Reg64 RegMm CondCode) [.bool]) ++ x64Scratch)
          (tupDstVecs (ts := [.bool])
            ((.flag cc, ()) : Tup (PDst Reg64 RegMm CondCode) [.bool]) ++ x64VecScratch) clob s
          (fun s' => (∃ rvs, P rvs ∧
              TRel (x64Mach.PDstHolds s') (as := [.bool]) (.flag cc, ()) rvs) ∧
            x64Mach.mem s' = x64Mach.mem s) post := by
      rintro swap rfl rfl hcond
      apply vecFallsTo_of_wp
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine Program.wp.append (stage2 hla hlb) ?_
      rintro s2 ⟨hd2, hg2, hv2, hra2, hrb2⟩
      refine Program.wp.mono
        (Directive.FallsTo.wp
          (vucomisd_fallsTo (if swap then rb else ra) (if swap then ra else rb) s2)) ?_
      rintro s' rfl
      refine ⟨⟨⟨(fcmpLeaf o .d va vb, ()), hP, .cons ?_ .nil⟩, hd2⟩,
        vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [tupDstVecs, tupFlatMap, PDst.vecs, List.nil_append, x64VecScratch,
              List.mem_cons, List.not_mem_nil, or_false, not_or] at hvr
            exact hv2 vr hvr.1 hvr.2) (Or.inl rfl)⟩
      dsimp only [x64Mach, Machine.PDstHolds]
      cases swap <;>
        simp only [↓reduceIte, Bool.false_eq_true, hra2, hrb2] at hcond ⊢ <;> exact hcond
    cases o with
    | gt =>
      cases cc <;> try (cases hc; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finishFlag false rfl rfl huc.1
    | ge =>
      cases cc <;> try (cases hc; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finishFlag false rfl rfl huc.2.1
    | lt =>
      cases cc <;> try (cases hc; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finishFlag true rfl rfl huc.2.2.1
    | le =>
      cases cc <;> try (cases hc; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finishFlag true rfl rfl huc.2.2.2.1
    | ord =>
      cases cc <;> try (cases hc; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finishFlag false rfl rfl huc.2.2.2.2.1
    | uno =>
      cases cc <;> try (cases hc; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finishFlag false rfl rfl huc.2.2.2.2.2.1
    | eq | ne => cases cc <;> cases hc

private theorem x64_jcc_step {h : Host} {k j : Nat} {cc : CondCode} {l : Sym} {s : MachineData}
    {post : MachineState → Prop}
    (hc : [ins (.jcc cc l)].IsInfixAt (x64Mach.prog h) k)
    (hj : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (ht : cc.interp s.status = true → x64Mach.Run h j s post)
    (hf : cc.interp s.status = false → x64Mach.Run h (k + 1) s post) :
    x64Mach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  simp only [t_step_simp]
  have hlab : Kraken.Labels.label! l = Host.addrOf j := hj
  cases hcc : cc.interp s.status with
  | true => simp only [↓reduceIte, Kraken.Effects.All, hlab]; exact ht hcc
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]; exact hf hcc

public theorem x64EmitF64CmpJcc_spec {h : Host} {k j : Nat} {o : FCmpOp} {f : Fmt}
    {pa pb : PArg Reg64 RegMm CondCode (.float f)} {inv : Bool} {l : Sym}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec f.width}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64CmpJcc o f pa pb inv l = some (c, clob))
    (hinf : c.IsInfixAt (x64Mach.prog h) k)
    (hlab : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (hpaV : ∀ vr ∈ pa.vecs ++ pb.vecs, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (.float f) pa va)
    (hhb : x64Mach.PArgHolds s (.float f) pb vb)
    (hk : ∀ s', x64Mach.Frame x64CondReads s s' x64Scratch x64VecScratch clob →
      x64Mach.mem s' = x64Mach.mem s →
      ((if inv then !(fcmpLeaf o f va vb) else fcmpLeaf o f va vb) = true →
        x64Mach.Run h j s' post) ∧
      ((if inv then !(fcmpLeaf o f va vb) else fcmpLeaf o f va vb) = false →
        x64Mach.Run h (k + c.length) s' post)) :
    x64Mach.Run h k s post := by
  letI := h
  cases f with
  | h | s | q => delta x64EmitF64CmpJcc emitCleanPair x64EmitF64CmpJccIns at hc; cases hc
  | d =>
    obtain ⟨⟨ci, cl'⟩, hci, he⟩ := Option.map_eq_some_iff.mp hc
    simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
    have himm_ne : ¬(∃ ca cb, pa = .imm ca ∧ pb = .imm cb) := by
      rintro ⟨ca, cb, rfl, rfl⟩
      delta x64EmitF64CmpJccIns at hci; cases hci
    have hpar : ((o == .ne && !inv) || (o == .eq && inv)) = true ∧
        ∃ la lb ra rb, x64StageF64Ins .mm14 pa = some (la, ra) ∧
          x64StageF64Ins .mm15 pb = some (lb, rb) ∧ cl' = maskAll ∧
          ci = la ++ lb ++
            [ x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb)))
            , insI (.jcc .p l), insI (.jcc .nz l) ] := by
      cases hp : ((o == .ne && !inv) || (o == .eq && inv)) with
      | false =>
        cases pa <;> cases pb <;>
          (delta x64EmitF64CmpJccIns at hci; simp [hp] at hci)
      | true =>
        refine ⟨rfl, ?_⟩
        cases pa with
        | gpr _ => cases hha
        | vec v1 =>
          cases pb with
          | gpr _ => cases hhb
          | vec v2 =>
            delta x64EmitF64CmpJccIns x64StageF64Ins at hci
            simp only [hp, ↓reduceIte, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at hci
            exact ⟨[], [], v1, v2, rfl, rfl, hci.2.symm, hci.1.symm⟩
          | imm cb =>
            delta x64EmitF64CmpJccIns x64StageF64Ins at hci
            simp only [hp, ↓reduceIte, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at hci
            exact ⟨[], x64Movi64Ins .mm15 cb, v1, .mm15, rfl, rfl, hci.2.symm, hci.1.symm⟩
        | imm ca =>
          cases pb with
          | gpr _ => cases hhb
          | imm cb => exact (himm_ne ⟨ca, cb, rfl, rfl⟩).elim
          | vec v2 =>
            delta x64EmitF64CmpJccIns x64StageF64Ins at hci
            simp only [hp, ↓reduceIte, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at hci
            exact ⟨x64Movi64Ins .mm14 ca, [], .mm14, v2, rfl, rfl, hci.2.symm, hci.1.symm⟩
    obtain ⟨hmode, la, lb, ra, rb, hla, hlb, rfl, rfl⟩ := hpar
    have hpaV1 : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch := fun vr hr =>
      hpaV vr (List.mem_append_left _ (by cases pa <;> exact hr))
    have hpaV2 : ∀ vr ∈ pargVecs pb, vr ∉ x64VecScratch := fun vr hr =>
      hpaV vr (List.mem_append_right _ (by cases pb <;> exact hr))
    have hsplit : emitClean (la ++ lb ++
        [x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb))),
          insI (.jcc .p l), insI (.jcc .nz l)]) =
        emitClean (la ++ lb ++ [x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb)))]) ++
          ([ins (.jcc .p l)] ++ [ins (.jcc .nz l)]) := by
      simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [hsplit] at hinf
    obtain ⟨hpre, hbr⟩ := List.IsInfixAt.append hinf
    obtain ⟨hjp, hjne⟩ := List.IsInfixAt.append hbr
    have ⟨hra, hwa⟩ := x64StageF64_wp .mm14 hla hpaV1 hha
    have hwpStage2 : @Program.wp h (emitClean (la ++ lb))
        (fun s2 => s2.dmem = s.dmem ∧
          (∀ r, r ≠ .r10 → s2.regs.get64 r = s.regs.get64 r) ∧
          (∀ vr, vr ≠ .mm14 → vr ≠ .mm15 → s2.zmms.get512 vr = s.zmms.get512 vr) ∧
          (s2.zmms.get512 ra).setWidth 64 = va ∧ (s2.zmms.get512 rb).setWidth 64 = vb)
        (fun _ _ => False) s := by
      rw [emitClean_append]
      refine Program.wp.append hwa ?_
      rintro s1 ⟨hd1, _, hg1, hv1, hra1⟩
      have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
        cases pb with
        | vec vr =>
          have hvr := ne_of_not_mem_x64VecScratch
            (hpaV2 vr (by dsimp only [pargVecs]; exact List.mem_cons_self))
          exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
        | imm _ => exact hhb
        | gpr _ => cases hhb
      have ⟨_, hwb⟩ := x64StageF64_wp .mm15 hlb hpaV2 hhb1
      refine Program.wp.mono hwb ?_
      rintro s2 ⟨hd2, _, hg2, hv2, hrb2⟩
      have hne15 : ra ≠ .mm15 := by rcases hra with ⟨_, h2⟩ | rfl; exact h2; decide
      exact ⟨hd2.trans hd1, fun r hr => (hg2 r hr).trans (hg1 r hr),
        fun vr h14 h15 => (hv2 vr h15).trans (hv1 vr h14), by rw [hv2 ra hne15, hra1], hrb2⟩
    have hwpPre : @Program.wp h
        (emitClean (la ++ lb ++ [x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb)))]))
        (fun s3 => s3.dmem = s.dmem ∧
          s3.status = sseUcomisdFlags va vb ∧
          (∀ r, r ≠ .r10 → s3.regs.get64 r = s.regs.get64 r) ∧
          (∀ vr, vr ≠ .mm14 → vr ≠ .mm15 → s3.zmms.get512 vr = s.zmms.get512 vr))
        (fun _ _ => False) s := by
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine Program.wp.append hwpStage2 ?_
      rintro s2 ⟨hd2, hg2, hv2, hra2, hrb2⟩
      refine Program.wp.mono (Directive.FallsTo.wp (vucomisd_fallsTo ra rb s2)) ?_
      rintro s3 rfl
      exact ⟨hd2, by simp only [hra2, hrb2], hg2, hv2⟩
    refine Program.wp.eventually hwpPre hpre ?_ (fun _ _ hf => hf.elim)
    rintro s3 ⟨hd3, hst3, hg3, hv3⟩
    have hfr3 : x64Mach.Frame x64CondReads s s3 x64Scratch x64VecScratch maskAll :=
      vecFrame_upd (fun r hr => hg3 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          have ⟨h14, h15⟩ := ne_of_not_mem_x64VecScratch hvr
          exact hv3 vr h14 h15) (Or.inl rfl)
    have hrun := hk s3 hfr3 hd3
    have huc := ucomisd_cond_eq va vb
    have hcond_eq : (if inv then !(fcmpLeaf o .d va vb) else fcmpLeaf o .d va vb) =
        (CondCode.nz.interp (sseUcomisdFlags va vb) ||
          CondCode.p.interp (sseUcomisdFlags va vb)) := by
      have hnp : CondCode.np.interp (sseUcomisdFlags va vb) =
          !CondCode.p.interp (sseUcomisdFlags va vb) := x64NegCond_interp .p _
      have hnz : CondCode.nz.interp (sseUcomisdFlags va vb) =
          !CondCode.z.interp (sseUcomisdFlags va vb) := x64NegCond_interp .z _
      cases o <;> cases inv <;> simp at hmode ⊢
      · rw [← huc.2.2.2.2.2.2.1, hnp, hnz]
        cases CondCode.z.interp (sseUcomisdFlags va vb) <;>
          cases CondCode.p.interp (sseUcomisdFlags va vb) <;> rfl
      · exact huc.2.2.2.2.2.2.2.symm
    have hlen : k + (emitClean (la ++ lb ++
        [x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb)))]) : List Directive).length + 1 + 1 =
        k + (emitClean (la ++ lb ++
          [x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb))),
           insI (.jcc .p l), insI (.jcc .nz l)]) : List Directive).length := by
      rw [hsplit]; simp [List.length_append]; omega
    refine x64_jcc_step hjp hlab ?_ ?_
    · intro hp
      rw [hst3] at hp
      exact hrun.1 (by rw [hcond_eq, hp, Bool.or_true])
    · intro hnp
      rw [hst3] at hnp
      refine x64_jcc_step hjne hlab ?_ ?_
      · intro hnz
        rw [hst3] at hnz
        exact hrun.1 (by rw [hcond_eq, hnz, Bool.true_or])
      · intro hz
        rw [hst3] at hz
        rw [hlen]
        exact hrun.2 (by rw [hcond_eq, hz, hnp]; rfl)

public theorem x64EmitF64Select_spec {h : Host} {k : Nat} {vd : RegMm}
    {pc : PArg Reg64 RegMm CondCode .bool} {pa pb : PArg Reg64 RegMm CondCode f64}
    {c : List Instr} {clob : FlagMask} {vc : Bool} {va vb : BitVec 64}
    {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64SelectIns vd pc pa pb = some (c, clob))
    (hpaG : ∀ r ∈ tupArgGprs (ts := [.bool, f64, f64]) (pc, pa, pb, ()), r ∉ x64Scratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [.bool, f64, f64]) (pc, pa, pb, ()) (vc, va, vb, ()))
    (hwp : (OpCode.select f64).wp (vc, va, vb, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hhc, _ | ⟨hha, _ | ⟨hhb, _⟩⟩⟩
  have hP : P (if vc then va else vb, ()) := hwp
  have finishCmov {la lb pre : List Instr} (cc : CondCode)
      (hla : x64LoadF64ToGprIns .r10 pa = some la)
      (hlb : x64LoadF64ToGprIns .r11 pb = some lb)
      (hpre : ∀ s2 : MachineData,
        s2.dmem = s.dmem → s2.status = s.status → s2.zmms = s.zmms →
        (∀ r, r ≠ .r10 → r ≠ .r11 → s2.regs.get64 r = s.regs.get64 r) →
        @Program.wp h (emitClean pre)
          (fun s3 => s3.dmem = s2.dmem ∧ s3.zmms = s2.zmms ∧ s3.regs = s2.regs ∧
            cc.interp s3.status = vc ∧ (clob = maskAll ∨ s3.status = s2.status))
          (fun _ _ => False) s2)
      (hc_eq : c = la ++ lb ++ (pre ++ [insI (.cmovcc cc (q .r11) (.reg (q .r10))),
        x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q .r11)))])) :
      x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
        ([vd] ++ x64VecScratch) clob s
        (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
    subst hc_eq; apply vecFallsTo_of_wp
    rw [List.append_assoc la lb, emitClean_append]
    refine Program.wp.append (x64LoadF64ToGpr_wp .r10 hla hha) ?_
    rintro s1 ⟨hd1, hs1, hz1, hg1⟩
    have hhb1 : x64Mach.PArgHolds s1 f64 pb vb := by
      cases pb with
      | vec _ => exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hz1]; exact hhb.2⟩
      | imm _ => exact hhb
      | gpr _ => cases hhb
    rw [emitClean_append]; refine Program.wp.append (x64LoadF64ToGpr_wp .r11 hlb hhb1) ?_
    rintro s2 ⟨hd2, hs2, hz2, hg2⟩
    rw [emitClean_append, emitClean_cons, emitClean_cons, emitClean_nil]
    refine Program.wp.append (hpre s2 (hd2.trans hd1) (hs2.trans hs1) (hz2.trans hz1)
      (fun r h10 h11 => by
        rw [hg2, Reg64s.get64_set64_of_ne _ _ _ _ h11.symm,
          hg1, Reg64s.get64_set64_of_ne _ _ _ _ h10.symm])) ?_
    rintro s3 ⟨hd3, hz3, hg3, hcc, hfl⟩
    refine x64_wp_step_dir (cmov64_reg_fallsTo cc .r11 .r10 s3) ?_
    rintro s4 ⟨hd4, hz4, hs4, hg4⟩
    refine x64_wp_step_last (IselStep.fallsTo_vmovIn64_reg vd .r11 s4) ?_
    rintro s' rfl
    have hr11 : s4.regs.get64 .r11 = if vc then va else vb := by
      rw [hg4, hcc, hg3]; cases vc
      · simp [hg2, Reg64s.get64_set64_same]
      · rw [hg2, Reg64s.get64_set64_of_ne _ _ _ _ (by decide : Reg64.r11 ≠ .r10),
          hg1, Reg64s.get64_set64_same]; simp
    refine ⟨⟨⟨(if vc then va else vb, ()), hP, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩,
      hd4.trans (hd3.trans (hd2.trans hd1))⟩,
      vecFrame_upd (fun r hr => by
        have hns := ne_of_not_mem_x64Scratch hr
        rw [hg4]; split <;> (try rw [Reg64s.get64_set64_of_ne _ _ _ _ hns.2.symm]) <;>
          rw [hg3, hg2, Reg64s.get64_set64_of_ne _ _ _ _ hns.2.symm,
            hg1, Reg64s.get64_set64_of_ne _ _ _ _ hns.1.symm])
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
          dsimp only; rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hz4, hz3, hz2, hz1])
        (hfl.elim Or.inl fun hst => Or.inr (hs4.trans (hst.trans (hs2.trans hs1))))⟩
    dsimp only [x64Mach]; rw [RegZmms.get512_set_xmm_same, hr11, setWidth_512_128_64]
  cases pc with
  | vec _ => cases hc
  | imm b =>
    rcases hhc with rfl
    dsimp only [x64EmitF64SelectIns] at hc
    have hhsel : x64Mach.PArgHolds s f64 (if b then pa else pb) (if b then va else vb) := by
      cases b <;> assumption
    cases hp : (if b then pa else pb) with
    | gpr _ => rw [hp] at hc; cases hc
    | vec vs =>
      rw [hp] at hc hhsel; simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovq_reg vd vs s)) ?_
      rintro s' rfl
      refine ⟨⟨⟨(if b then va else vb, ()), hP, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, rfl⟩,
        vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
          exact RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1) _) (Or.inr rfl)⟩
      dsimp only [x64Mach]; rw [RegZmms.get512_set_xmm_same, setWidth_512_128_64, hhsel.2]; rfl
    | imm cv =>
      rw [hp] at hc hhsel; have hcv : cv = (if b then va else vb) := hhsel; subst hcv
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp
      refine Program.wp.mono (x64Movi64_wp vd (if b then va else vb) s) ?_
      rintro s' ⟨hd, hs, hg, hv, hvd'⟩
      refine ⟨⟨⟨(if b then va else vb, ()), hP, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd⟩,
        vecFrame_upd (fun r hr => hg r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
            exact hv vr hvr.1) (Or.inr hs)⟩
      dsimp only [x64Mach]; rw [hvd', setWidth_512_128_64]
  | flag cc =>
    dsimp only [x64EmitF64SelectIns] at hc
    peel1 hc => la hla; peel1 hc => lb hlb
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨hc_eq, rfl⟩
    exact finishCmov (pre := []) cc hla hlb
      (fun _ _ hs2 _ _ => Program.wp_nil ⟨rfl, rfl, rfl, by rw [hs2]; exact hhc, Or.inr rfl⟩)
      hc_eq.symm
  | gpr rc =>
    dsimp only [x64EmitF64SelectIns] at hc
    peel1 hc => la hla; peel1 hc => lb hlb
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨hc_eq, rfl⟩
    have hrc := ne_of_not_mem_x64Scratch
      (hpaG rc (by dsimp only [tupArgGprs, tupFlatMap, PArg.gprs]; exact List.mem_cons_self))
    exact finishCmov (pre := [ins8I (.test (.reg (b8 rc)) (.reg (b8 rc)))]) .nz hla hlb
      (fun s2 _ _ _ hregs => by
        simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (test8_self_fallsTo rc s2) ?_
        rintro s3 ⟨hd3, hz3, hg3, hnz3⟩
        refine ⟨hd3, hz3, hg3, ?_, Or.inl trivial⟩
        rw [hnz3, hregs rc hrc.1 hrc.2, hhc]; cases vc <;> decide)
      hc_eq.symm

public theorem x64EmitF64BitcastToI64_spec {h : Host} {k : Nat} {rd : Reg64}
    {pa : PArg Reg64 RegMm CondCode f64} {la : List Instr} {va : BitVec 64}
    {P : Tup Val [i64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hla : x64LoadF64ToGprIns rd pa = some la)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64]) (pa, ()) (va, ()))
    (hwp : (OpCode.bitcast f64 i64 rfl).wp (va, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean la) ([rd] ++ x64Scratch)
      ([] ++ x64VecScratch) maskNone s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [i64]) (.gpr rd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hha, _⟩
  apply vecFallsTo_of_wp
  refine Program.wp.mono (x64LoadF64ToGpr_wp rd hla hha) ?_
  rintro s' ⟨hd, hs, hz, hg⟩
  refine ⟨⟨⟨(va, ()), hwp, .cons ⟨by decide, by
    dsimp only [x64Mach]; rw [hg, Reg64s.get64_set64_same, BitVec.setWidth_eq]⟩ .nil⟩, hd⟩,
    vecFrame_upd (fun r hr => by
      simp only [List.cons_append, List.mem_cons, not_or] at hr
      rw [hg, Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1)]) (fun _ _ => by rw [hz]) (Or.inr hs)⟩

public theorem x64EmitI64BitcastToF64_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode i64} {c : List Instr} {clob : FlagMask} {va : BitVec 64}
    {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : (match pa with
      | .gpr rs => some ([x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q rs)))], maskNone)
      | .imm cv => some (x64Movi64Ins vd cv, maskNone)
      | _ => none) = some (c, clob))
    (hhold : TRel (x64Mach.PArgHolds s) (as := [i64]) (pa, ()) (va, ()))
    (hwp : (OpCode.bitcast i64 f64 rfl).wp (va, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hha, _⟩
  cases pa with
  | vec _ => cases hc
  | gpr rs =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_vmovIn64_reg vd rs s)) ?_
    rintro s' rfl
    have hrs : s.regs.get64 rs = va := by simpa [BitVec.setWidth_eq] using hha.2
    refine ⟨⟨⟨(va, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, rfl⟩,
      vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
        exact RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1) _) (Or.inr rfl)⟩
    dsimp only [x64Mach]; rw [RegZmms.get512_set_xmm_same, hrs, setWidth_512_128_64]
  | imm cv =>
    rcases hha with rfl
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    apply vecFallsTo_of_wp
    refine Program.wp.mono (x64Movi64_wp vd cv s) ?_
    rintro s' ⟨hd, hs, hg, hv, hvd'⟩
    refine ⟨⟨⟨(cv, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd⟩,
      vecFrame_upd (fun r hr => hg r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
          exact hv vr hvr.1) (Or.inr hs)⟩
    dsimp only [x64Mach]; rw [hvd', setWidth_512_128_64]

public theorem x64EmitSitofp64_spec {h : Host} {k : Nat} {n : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {c : List Instr} {clob : FlagMask}
    {va : BitVec n} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitSitofp64Ins n vd pa = some (c, clob))
    (hhold : TRel (x64Mach.PArgHolds s) (as := [.bits n]) (pa, ()) (va, ()))
    (hwp : (OpCode.sitofp n .d).wp (va, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hha, _⟩
  cases pa with
  | vec _ => cases hc
  | imm cv =>
    rcases hha with rfl; delta x64EmitSitofp64Ins at hc; dsimp only at hc
    cases hw : (n == 8 || n == 16 || n == 32 || n == 64) with
    | false => rw [hw] at hc; cases hc
    | true =>
      rw [hw, ite_eq_left rfl] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp
      refine Program.wp.mono (x64Movi64_wp vd _ s) ?_
      rintro s' ⟨hd, hs, hg, hv, hvd'⟩
      refine ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd⟩,
        vecFrame_upd (fun r hr => hg r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
            exact hv vr hvr.1) (Or.inr hs)⟩
      dsimp only [x64Mach]; rw [hvd', setWidth_512_128_64]
  | gpr rs =>
    have finishS32 (hle32 : n ≤ 32) (sxI : Instr)
        (hsx : Directive.FallsTo (.instr sxI) s
          (· = { s with regs := (s.regs.set64 .r10
            ((((s.regs.get64 rs).setWidth n).signExtend 32).setWidth 64)) }))
        (hc_eq : c = [sxI, x64Avx128I (.vcvtsi2sd .W32 (.xmm vd) (.xmm vd) (.reg (d .r10)))])
        (hcl : clob = maskNone) :
        x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
          ([vd] ++ x64VecScratch) clob s
          (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
            x64Mach.mem s' = x64Mach.mem s) post := by
      subst hc_eq hcl; apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
      refine x64_wp_step_dir hsx ?_; rintro _ rfl
      refine x64_wp_step_last (vcvtsi2sd32_fallsTo vd vd .r10 _) ?_; rintro _ rfl
      have hv32 : (((((s.regs.get64 rs).setWidth n).signExtend 32).setWidth 64).setWidth 32).toInt =
          va.toInt := by
        rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, hha.2,
          BitVec.toInt_signExtend_of_le hle32]
      refine ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, rfl⟩,
        vecFrame_upd (fun r hr =>
          Reg64s.get64_set64_of_ne _ _ _ _ (ne_of_not_mem_x64Scratch hr).1.symm)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
            exact RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1) _) (Or.inr rfl)⟩
      dsimp only [x64Mach, sseCvtSi2Sd, packFloat, Fmt.format, BitVec.cast_eq]
      rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, Reg64s.get64_set64_same, hv32]
    by_cases hn8 : n = 8
    · subst hn8; dsimp only [x64EmitSitofp64Ins] at hc
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨hc_eq, hcl⟩
      exact finishS32 (by decide) _ (IselStep.fallsTo_movsx8 .W32 (Or.inl rfl) s .r10 rs)
        hc_eq.symm hcl.symm
    · by_cases hn16 : n = 16
      · subst hn16; dsimp only [x64EmitSitofp64Ins] at hc
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨hc_eq, hcl⟩
        exact finishS32 (by decide) _ (IselStep.fallsTo_movsx16 .W32 (Or.inl rfl) s .r10 rs)
          hc_eq.symm hcl.symm
      · by_cases hn32 : n = 32
        · subst hn32; dsimp only [x64EmitSitofp64Ins] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (vcvtsi2sd32_fallsTo vd vd rs s)) ?_
          rintro s' rfl
          refine ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, rfl⟩,
            vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
              simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
              exact RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1) _) (Or.inr rfl)⟩
          dsimp only [x64Mach, sseCvtSi2Sd, packFloat, Fmt.format, BitVec.cast_eq]
          rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, hha.2]
        · by_cases hn64 : n = 64
          · subst hn64; dsimp only [x64EmitSitofp64Ins] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
            refine Program.wp.mono (Directive.FallsTo.wp (vcvtsi2sd64_fallsTo vd vd rs s)) ?_
            rintro s' rfl
            have hrs : s.regs.get64 rs = va := by simpa [BitVec.setWidth_eq] using hha.2
            refine ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, rfl⟩,
              vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
                simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
                exact RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1) _) (Or.inr rfl)⟩
            dsimp only [x64Mach, sseCvtSi2Sd, packFloat, Fmt.format, BitVec.cast_eq]
            rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, hrs]
          · delta x64EmitSitofp64Ins x64EmitSitofp64Ins.match_3
              x64EmitSitofp64Ins._sparseCasesOn_3 x64EmitSitofp64Ins.match_1 at hc
            dsimp only at hc
            rw [dif_neg_p hn8, dif_neg_p hn16, dif_neg_p hn32, dif_neg_p hn64] at hc
            cases hc

private theorem setWidth64_toInt_eq_toNat {n : Nat} (hn : n ≤ 32) (v : BitVec n) :
    (v.setWidth 64).toInt = (v.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  have hlt : v.toNat < 2 ^ 63 :=
    Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega

public theorem x64EmitUitofp64_spec {h : Host} {k : Nat} {n : Nat} {vd : RegMm}
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {c : List Instr} {clob : FlagMask}
    {va : BitVec n} {P : Tup Val [f64] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUitofp64Ins n vd pa = some (c, clob))
    (hpaG : ∀ r ∈ tupArgGprs (ts := [.bits n]) (pa, ()), r ∉ x64Scratch) (hvd : vd ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [.bits n]) (pa, ()) (va, ()))
    (hwp : (OpCode.uitofp n .d).wp (va, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hha, _⟩
  cases pa with
  | vec _ => cases hc
  | imm cv =>
    rcases hha with rfl; delta x64EmitUitofp64Ins at hc; dsimp only at hc
    cases hw : (n == 8 || n == 16 || n == 32 || n == 64) with
    | false => rw [hw] at hc; cases hc
    | true =>
      rw [hw, ite_eq_left rfl] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp
      refine Program.wp.mono (x64Movi64_wp vd _ s) ?_
      rintro s' ⟨hd, hs, hg, hv, hvd'⟩
      refine ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd⟩,
        vecFrame_upd (fun r hr => hg r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
            exact hv vr hvr.1) (Or.inr hs)⟩
      dsimp only [x64Mach]; rw [hvd', setWidth_512_128_64]
  | gpr rs =>
    have hrs_ns := ne_of_not_mem_x64Scratch
      (hpaG rs (by dsimp only [tupArgGprs, tupFlatMap, PArg.gprs]; exact List.mem_cons_self))
    have hvd_ns := ne_of_not_mem_x64VecScratch hvd
    have finishU32 (w : Width) (hw_eq : w.bits = n) (hle32 : w.bits ≤ 32)
        (movI : Instr)
        (hmov : Directive.FallsTo (.instr movI) s
          (· = { s with regs := (s.regs.set64 .r10
            (((s.regs.get64 rs).setWidth w.bits).setWidth 64)) }))
        (hc_eq : c = [movI, x64Avx128I (.vcvtsi2sd .W64 (.xmm vd) (.xmm vd) (.reg (q .r10)))])
        (hcl : clob = maskNone) :
        x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
          ([vd] ++ x64VecScratch) clob s
          (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [f64]) (.vec vd, ()) rvs) ∧
            x64Mach.mem s' = x64Mach.mem s) post := by
      subst hw_eq hc_eq hcl
      apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil]
      refine x64_wp_step_dir hmov ?_; rintro _ rfl
      refine x64_wp_step_last (vcvtsi2sd64_fallsTo vd vd .r10 _) ?_; rintro _ rfl
      refine ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, rfl⟩,
        vecFrame_upd (fun r hr =>
          Reg64s.get64_set64_of_ne _ _ _ _ (ne_of_not_mem_x64Scratch hr).1.symm)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
            exact RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1) _) (Or.inr rfl)⟩
      dsimp only [x64Mach, sseCvtSi2Sd, packFloat, Fmt.format, BitVec.cast_eq]
      rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, Reg64s.get64_set64_same, hha.2,
        setWidth64_toInt_eq_toNat hle32]
    by_cases hn8 : n = 8
    · subst hn8; dsimp only [x64EmitUitofp64Ins] at hc
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨hc_eq, hcl⟩
      exact finishU32 .W8 rfl (by decide) _ (IselStep.fallsTo_movzx8 s .r10 rs) hc_eq.symm hcl.symm
    · by_cases hn16 : n = 16
      · subst hn16; dsimp only [x64EmitUitofp64Ins] at hc
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨hc_eq, hcl⟩
        exact finishU32 .W16 rfl (by decide) _ (IselStep.fallsTo_movzx16 s .r10 rs)
          hc_eq.symm hcl.symm
      · by_cases hn32 : n = 32
        · subst hn32; dsimp only [x64EmitUitofp64Ins] at hc
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨hc_eq, hcl⟩
          exact finishU32 .W32 rfl (by decide) _ (IselStep.fallsTo_movl32 s .r10 rs)
            hc_eq.symm hcl.symm
        · by_cases hn64 : n = 64
          · subst hn64; dsimp only [x64EmitUitofp64Ins] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            have hrs : s.regs.get64 rs = va := by simpa [BitVec.setWidth_eq] using hha.2
            apply vecFallsTo_of_wp
            simp only [emitClean_append, emitClean_cons, emitClean_nil,
              List.cons_append, List.nil_append]
            refine x64_wp_step_dir (IselStep.fallsTo_mov64 s .r10 rs) ?_; rintro _ rfl
            refine x64_wp_step_dir (shr64_32_fallsTo .r10 _) ?_; rintro s2 ⟨hd2, hz2, hg2⟩
            refine x64_wp_step_dir (vcvtsi2sd64_fallsTo .mm14 .mm14 .r10 s2) ?_; rintro _ rfl
            refine x64_wp_step_dir (IselStep.fallsTo_movl32 _ .r10 rs) ?_; rintro _ rfl
            refine x64_wp_step_dir (vcvtsi2sd64_fallsTo vd vd .r10 _) ?_; rintro _ rfl
            refine Program.wp.append (x64Movi64_wp .mm15 0x41F0000000000000#64 _) ?_
            rintro s6 ⟨hd6, _, hg6, hv6, h15⟩
            refine x64_wp_step_last (vfmadd231sd_fallsTo vd .mm14 .mm15 s6) ?_; rintro _ rfl
            have hs2_r10 : s2.regs.get64 .r10 = va >>> 32 := by
              rw [hg2, Reg64s.get64_set64_same]; dsimp only; rw [Reg64s.get64_set64_same, hrs]
            have hs2_rs : s2.regs.get64 rs = va := by
              rw [hg2, Reg64s.get64_set64_of_ne _ _ _ _ hrs_ns.1.symm]
              dsimp only; rw [Reg64s.get64_set64_of_ne _ _ _ _ hrs_ns.1.symm, hrs]
            refine ⟨⟨⟨(_, ()), hwp, .cons (vecHolds_f64_of_setWidth ?_) .nil⟩, hd6.trans hd2⟩,
              vecFrame_upd (fun r hr => by
                have hns := ne_of_not_mem_x64Scratch hr
                rw [hg6 r hns.1]; dsimp only; rw [Reg64s.get64_set64_of_ne _ _ _ _ hns.1.symm, hg2,
                  Reg64s.get64_set64_of_ne _ _ _ _ hns.1.symm]
                dsimp only; rw [Reg64s.get64_set64_of_ne _ _ _ _ hns.1.symm])
                (fun vr hvr => by
                  simp only [x64VecScratch, List.mem_cons,
                    List.not_mem_nil, or_false, not_or] at hvr
                  dsimp only
                  rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1), hv6 vr hvr.2.2]
                  dsimp only; rw [
                    RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.1),
                    RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.2.1), hz2]) (Or.inl rfl)⟩
            dsimp only [x64Mach]
            rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth,
              hv6 vd hvd_ns.2, hv6 .mm14 (by decide), h15,
              RegZmms.get512_set_xmm_same, replaceLow_64_setWidth,
              RegZmms.get512_set_xmm_of_ne _ hvd_ns.1, RegZmms.get512_set_xmm_same,
              replaceLow_64_setWidth, Reg64s.get64_set64_same, hs2_r10, hs2_rs,
              setWidth_512_128_64]
            exact uitofp64_fma_exact va
          · delta x64EmitUitofp64Ins x64EmitSitofp64Ins.match_3
              x64EmitSitofp64Ins._sparseCasesOn_3 x64EmitSitofp64Ins.match_1 at hc
            dsimp only at hc
            rw [dif_neg_p hn8, dif_neg_p hn16, dif_neg_p hn32, dif_neg_p hn64] at hc
            cases hc

private theorem vecFrame_set64_stage14 {s s1 : MachineData} {rd : Reg64} {v : BitVec 64}
    (hs1 : s1.status = s.status) (hg1 : ∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r)
    (hv1 : ∀ vr, vr ≠ .mm14 → s1.zmms.get512 vr = s.zmms.get512 vr) :
    x64Mach.Frame x64CondReads s { s1 with regs := s1.regs.set64 rd v }
      ([rd] ++ x64Scratch) ([] ++ x64VecScratch) maskNone :=
  vecFrame_upd (fun r hr => by
      simp only [List.cons_append, List.nil_append, x64Scratch, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hr
      dsimp only; rw [Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1)]; exact hg1 r hr.2.1)
    (fun vr hvr => by
      simp only [List.nil_append, x64VecScratch, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hvr
      exact hv1 vr hvr.1) (Or.inr hs1)

public theorem x64EmitFptosi64_spec {h : Host} {k : Nat} {n : Nat} {rd : Reg64}
    {pa : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va : BitVec 64} {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitFptosi64Ins n rd pa = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64]) (pa, ()) (va, ()))
    (hwp : (OpCode.fptosi .d n).wp (va, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([rd] ++ x64Scratch)
      ([] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [.bits n]) (.gpr rd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitFptosi64Ins] at hc
  peel1 hc => ⟨la, ra⟩ hla
  rcases hhold with _ | ⟨hha, _⟩
  dsimp only [OpCode.wp] at hwp
  have hn0 : n ≠ 0 := by intro h0; subst h0; cases hc
  simp only [hn0, ↓reduceIte] at hwp
  have ⟨_, hwa⟩ := x64StageF64_wp .mm14 hla
      (fun vr hr => hpaV vr
        (by simp only [tupArgVecs, tupFlatMap, List.append_nil, ← pargVecs_eq_vecs]; exact hr)) hha
  have finish32 : (hn : n = 8 ∨ n = 16 ∨ n = 32) →
      c = la ++ [x64Avx128I (.vcvttsd2si .W32 (d rd) (.avx (.xmm ra)))] → clob = maskNone →
      x64Mach.FallsTo x64CondReads h k (emitClean c) ([rd] ++ x64Scratch)
        ([] ++ x64VecScratch) clob s
        (fun s' => (∃ rvs, P rvs ∧
            TRel (x64Mach.PDstHolds s') (as := [.bits n]) (.gpr rd, ()) rvs) ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
    rintro hn rfl rfl
    apply vecFallsTo_of_wp; rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine Program.wp.append hwa ?_
    rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
    refine Program.wp.mono (Directive.FallsTo.wp (vcvttsd2si32_fallsTo rd ra s1)) ?_
    rintro s' rfl
    refine ⟨⟨?_, hd1⟩, vecFrame_set64_stage14 hs1 hg1 hv1⟩
    have hle : n ≤ 64 := by rcases hn with rfl | rfl | rfl <;> decide
    cases htu : truncToInt (unpackFloat .d va) with
    | none =>
      rw [htu] at hwp
      exact ⟨(_, ()), hwp _, .cons ⟨hle, rfl⟩ .nil⟩
    | some z =>
      rw [htu] at hwp
      by_cases hrng : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
      · simp [hrng] at hwp
        have htu' : sseTruncToInt (Float.Model.UnpackedFloat.unpack .binary64 va) = some z := by
          rw [sseTruncToInt_eq_truncToInt]; exact htu
        have h32 : -(2 ^ (32 - 1) : Int) ≤ z ∧ z < (2 ^ (32 - 1) : Int) := by
          rcases hn with rfl | rfl | rfl <;> omega
        have hcvt : sseCvtTsd2Si .W32 va = BitVec.ofInt 32 z := by
          dsimp only [sseCvtTsd2Si, Width.bits]; rw [htu']; exact ite_eq_left h32
        refine ⟨(BitVec.ofInt n z, ()), hwp, .cons ⟨hle, ?_⟩ .nil⟩
        dsimp only [x64Mach]
        rw [Reg64s.get64_set64_same, hra1, hcvt,
          BitVec.setWidth_setWidth_of_le _ (by rcases hn with rfl | rfl | rfl <;> decide)]
        rcases hn with rfl | rfl | rfl <;> exact setWidth_ofInt_le (by decide) z
      · simp [hrng] at hwp
        exact ⟨(_, ()), hwp _, .cons ⟨hle, rfl⟩ .nil⟩
  by_cases hn8 : n = 8
  · subst hn8; simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    exact finish32 (Or.inl rfl) rfl rfl
  · by_cases hn16 : n = 16
    · subst hn16; simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finish32 (Or.inr (Or.inl rfl)) rfl rfl
    · by_cases hn32 : n = 32
      · subst hn32; simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
        exact finish32 (Or.inr (Or.inr rfl)) rfl rfl
      · by_cases hn64 : n = 64
        · subst hn64
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          apply vecFallsTo_of_wp; rw [emitClean_append, emitClean_cons, emitClean_nil]
          refine Program.wp.append hwa ?_
          rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
          refine Program.wp.mono (Directive.FallsTo.wp (vcvttsd2si64_fallsTo rd ra s1)) ?_
          rintro s' rfl
          refine ⟨⟨?_, hd1⟩, vecFrame_set64_stage14 hs1 hg1 hv1⟩
          cases htu : truncToInt (unpackFloat .d va) with
          | none =>
            rw [htu] at hwp
            exact ⟨(_, ()), hwp _, .cons ⟨by decide, rfl⟩ .nil⟩
          | some z =>
            rw [htu] at hwp; dsimp only at hwp; split at hwp
            · rename_i hrng
              have htu' :
                  sseTruncToInt (Float.Model.UnpackedFloat.unpack .binary64 va) = some z := by
                rw [sseTruncToInt_eq_truncToInt]; exact htu
              have hcvt : sseCvtTsd2Si .W64 va = BitVec.ofInt 64 z := by
                dsimp only [sseCvtTsd2Si, Width.bits]; rw [htu']; exact ite_eq_left hrng
              refine ⟨(BitVec.ofInt 64 z, ()), hwp, .cons ⟨by decide, ?_⟩ .nil⟩
              dsimp only [x64Mach]
              rw [Reg64s.get64_set64_same, hra1, hcvt, BitVec.setWidth_eq]
            · exact ⟨(_, ()), hwp _, .cons ⟨by decide, rfl⟩ .nil⟩
        · delta x64EmitFptosi64Ins.match_1 at hc; dsimp only at hc
          rw [dif_neg_p hn8, dif_neg_p hn16, dif_neg_p hn32, dif_neg_p hn64] at hc
          cases hc

public theorem x64EmitFptoui64_spec {h : Host} {k : Nat} {n : Nat} {rd : Reg64}
    {pa : PArg Reg64 RegMm CondCode f64} {c : List Instr} {clob : FlagMask}
    {va : BitVec 64} {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitFptoui64Ins n rd pa = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [f64]) (pa, ()), vr ∉ x64VecScratch)
    (hdG : rd ∉ x64Scratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [f64]) (pa, ()) (va, ()))
    (hwp : (OpCode.fptoui .d n).wp (va, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([rd] ++ x64Scratch)
      ([] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [.bits n]) (.gpr rd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  rcases hhold with _ | ⟨hha, _⟩
  dsimp only [OpCode.wp] at hwp
  have finishSmall : (hn : n = 8 ∨ n = 16 ∨ n = 32) →
      ∀ {la ra}, x64StageF64Ins .mm14 pa = some (la, ra) →
      c = la ++ [x64Avx128I (.vcvttsd2si .W64 (q rd) (.avx (.xmm ra)))] → clob = maskNone →
      x64Mach.FallsTo x64CondReads h k (emitClean c) ([rd] ++ x64Scratch)
        ([] ++ x64VecScratch) clob s
        (fun s' => (∃ rvs, P rvs ∧
            TRel (x64Mach.PDstHolds s') (as := [.bits n]) (.gpr rd, ()) rvs) ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
    rintro hn la ra hla rfl rfl
    have ⟨_, hwa⟩ := x64StageF64_wp .mm14 hla
      (fun vr hr => hpaV vr
        (by simp only [tupArgVecs, tupFlatMap, List.append_nil, ← pargVecs_eq_vecs]; exact hr)) hha
    apply vecFallsTo_of_wp; rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine Program.wp.append hwa ?_
    rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
    refine Program.wp.mono (Directive.FallsTo.wp (vcvttsd2si64_fallsTo rd ra s1)) ?_
    rintro s' rfl
    refine ⟨⟨?_, hd1⟩, vecFrame_set64_stage14 hs1 hg1 hv1⟩
    have hle : n ≤ 64 := by rcases hn with rfl | rfl | rfl <;> decide
    cases htu : truncToInt (unpackFloat .d va) with
    | none =>
      rw [htu] at hwp
      exact ⟨(_, ()), hwp _, .cons ⟨hle, rfl⟩ .nil⟩
    | some z =>
      rw [htu] at hwp
      by_cases hrng : 0 ≤ z ∧ z < (2 ^ n : Int)
      · simp [hrng] at hwp
        have htu' : sseTruncToInt (Float.Model.UnpackedFloat.unpack .binary64 va) = some z := by
          rw [sseTruncToInt_eq_truncToInt]; exact htu
        have h64 : -(2 ^ (64 - 1) : Int) ≤ z ∧ z < (2 ^ (64 - 1) : Int) := by
          rcases hn with rfl | rfl | rfl <;> omega
        have hcvt : sseCvtTsd2Si .W64 va = BitVec.ofInt 64 z := by
          dsimp only [sseCvtTsd2Si, Width.bits]; rw [htu']; exact ite_eq_left h64
        refine ⟨(BitVec.ofInt n z, ()), hwp, .cons ⟨hle, ?_⟩ .nil⟩
        dsimp only [x64Mach]
        rw [Reg64s.get64_set64_same, hra1, hcvt]
        rcases hn with rfl | rfl | rfl <;> exact setWidth_ofInt_le (by decide) z
      · simp [hrng] at hwp
        exact ⟨(_, ()), hwp _, .cons ⟨hle, rfl⟩ .nil⟩
  by_cases hn8 : n = 8
  · subst hn8; dsimp only [x64EmitFptoui64Ins] at hc; peel1 hc => ⟨la, ra⟩ hla
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    exact finishSmall (Or.inl rfl) hla rfl rfl
  · by_cases hn16 : n = 16
    · subst hn16; dsimp only [x64EmitFptoui64Ins] at hc; peel1 hc => ⟨la, ra⟩ hla
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      exact finishSmall (Or.inr (Or.inl rfl)) hla rfl rfl
    · by_cases hn32 : n = 32
      · subst hn32; dsimp only [x64EmitFptoui64Ins] at hc; peel1 hc => ⟨la, ra⟩ hla
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
        exact finishSmall (Or.inr (Or.inr rfl)) hla rfl rfl
      · by_cases hn64 : n = 64
        · subst hn64; dsimp only [x64EmitFptoui64Ins] at hc
          cases pa with
          | gpr _ => cases hc
          | imm ca =>
            rcases hha with rfl
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            apply vecFallsTo_of_wp; simp only [emitClean_cons, emitClean_nil, x64MoviI]
            isel_steps
            refine ⟨⟨?_, rfl⟩, vecFrame_upd (fun r hr => by
                simp only [List.cons_append, List.mem_cons, not_or] at hr
                exact Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1))
                  (fun _ _ => rfl) (Or.inr rfl)⟩
            cases htu : truncToInt (unpackFloat .d ca) with
            | none =>
              rw [htu] at hwp
              exact ⟨(_, ()), hwp _, .cons ⟨by decide, rfl⟩ .nil⟩
            | some z =>
              rw [htu] at hwp; dsimp only at hwp; split at hwp
              · refine ⟨(BitVec.ofInt 64 z, ()), hwp, .cons ⟨by decide, ?_⟩ .nil⟩
                dsimp only [x64Mach]; rw [Reg64s.get64_set64_same, BitVec.setWidth_eq]
              · exact ⟨(_, ()), hwp _, .cons ⟨by decide, rfl⟩ .nil⟩
          | vec rva =>
            have hrva := ne_of_not_mem_x64VecScratch (hpaV rva
              (by dsimp only [tupArgVecs, tupFlatMap, PArg.vecs]; exact List.mem_cons_self))
            have hrd := ne_of_not_mem_x64Scratch hdG
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            apply vecFallsTo_of_wp
            simp only [emitClean_append, emitClean_cons, emitClean_nil, x64MoviI]
            refine Program.wp.append (x64Movi64_wp .mm14 0x43E0000000000000#64 s) ?_
            rintro s1 ⟨hd1, _, hg1, hv1, h14⟩
            refine Program.wp.cons (Directive.FallsTo.wp (vsubsd_fallsTo .mm15 rva .mm14 s1)) ?_
            rintro s2 rfl
            refine Program.wp.cons (Directive.FallsTo.wp (vcvttsd2si64_fallsTo .r10 rva _)) ?_
            rintro s3 rfl
            refine Program.wp.cons (Directive.FallsTo.wp (vcvttsd2si64_fallsTo .r11 .mm15 _)) ?_
            rintro s4 rfl
            refine Program.wp.cons
              (Directive.FallsTo.wp (IselStep.fallsTo_movi64 _ rd 0x8000000000000000#64)) ?_
            rintro s5 rfl
            refine Program.wp.cons (Directive.FallsTo.wp (xor64_reg_fallsTo .r11 rd _)) ?_
            rintro s6 ⟨hd6, hz6, hg6⟩
            refine Program.wp.cons (Directive.FallsTo.wp (vucomisd_fallsTo rva .mm14 s6)) ?_
            rintro s7 rfl
            refine Program.wp.cons (Directive.FallsTo.wp (cmov64_reg_fallsTo .nc .r10 .r11 _)) ?_
            rintro s8 ⟨hd8, hz8, _, hg8⟩
            refine Program.wp.mono (Directive.FallsTo.wp (IselStep.fallsTo_mov64 s8 rd .r10)) ?_
            rintro s' rfl
            refine ⟨⟨?_, hd8.trans (hd6.trans hd1)⟩, vecFrame_upd (fun r hr => by
                simp only [List.cons_append, List.nil_append, x64Scratch,
          List.mem_cons, List.not_mem_nil, or_false,
                  not_or] at hr
                dsimp only; rw [Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1), hg8]
                split <;>
                  (try rw [Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.1)]) <;>
                  (dsimp only
                   rw [hg6, Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.2)]
                   dsimp only; rw [
                    Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.1),
                    Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.2),
                    Reg64s.get64_set64_of_ne _ _ _ _ (Ne.symm hr.2.1)])
                · exact hg1 r hr.2.1
                · exact hg1 r hr.2.1)
                (fun vr hvr => by
                  simp only [List.nil_append, x64VecScratch,
                  List.mem_cons, List.not_mem_nil, or_false,
                    not_or] at hvr
                  dsimp only; rw [hz8, hz6]; dsimp only
                  rw [RegZmms.get512_set_xmm_of_ne _ (Ne.symm hvr.2), hv1 vr hvr.1])
                (Or.inl rfl)⟩
            cases htu : truncToInt (unpackFloat .d va) with
            | none =>
              rw [htu] at hwp
              exact ⟨(_, ()), hwp _, .cons ⟨by decide, rfl⟩ .nil⟩
            | some z =>
              rw [htu] at hwp; dsimp only at hwp; split at hwp
              · rename_i hrng
                have h14_64 : (s1.zmms.get512 .mm14).setWidth 64 = 0x43E0000000000000#64 := by
                  rw [h14, setWidth_512_128_64]
                have hrva_64 : (s1.zmms.get512 rva).setWidth 64 = va := by
                  rw [hv1 rva hrva.1]; exact hha.2
                have h15_64 : ((s1.zmms.set (.xmm .mm15)
                    (((s1.zmms.get512 rva).setWidth 128).replaceLow
                      (sseBinOp64 (· - ·) ((s1.zmms.get512 rva).setWidth 64)
                        ((s1.zmms.get512 .mm14).setWidth 64)))).get512 .mm15).setWidth 64 =
                    sseBinOp64 (· - ·) va 0x43E0000000000000#64 := by
                  rw [RegZmms.get512_set_xmm_same, replaceLow_64_setWidth, hrva_64, h14_64]
                have hs6_rva : (s6.zmms.get512 rva).setWidth 64 = va := by
                  rw [hz6, RegZmms.get512_set_xmm_of_ne _ hrva.2.symm, hrva_64]
                have hs6_14 : (s6.zmms.get512 .mm14).setWidth 64 = 0x43E0000000000000#64 := by
                  rw [hz6, RegZmms.get512_set_xmm_of_ne _ (by decide), h14_64]
                have hs6_r10 : s6.regs.get64 .r10 = sseCvtTsd2Si .W64 va := by
                  rw [hg6, Reg64s.get64_set64_of_ne _ _ _ _ (by decide)]; dsimp only
                  rw [Reg64s.get64_set64_of_ne _ _ _ _ hrd.1,
                    Reg64s.get64_set64_of_ne _ _ _ _ (by decide),
                    Reg64s.get64_set64_same, RegZmms.get512_set_xmm_of_ne _ hrva.2.symm, hrva_64]
                have hs6_r11 : s6.regs.get64 .r11 =
                    sseCvtTsd2Si .W64 (sseBinOp64 (· - ·) va 0x43E0000000000000#64) ^^^
                      0x8000000000000000#64 := by
                  rw [hg6, Reg64s.get64_set64_same]; dsimp only
                  rw [Reg64s.get64_set64_of_ne _ _ _ _ hrd.2,
                    Reg64s.get64_set64_same, Reg64s.get64_set64_same, h15_64]
                refine ⟨(BitVec.ofInt 64 z, ()), hwp, .cons ⟨by decide, ?_⟩ .nil⟩
                dsimp only [x64Mach]
                rw [Reg64s.get64_set64_same, BitVec.setWidth_eq, hg8, hs6_rva, hs6_14]
                split
                · rename_i hcnd
                  rw [Reg64s.get64_set64_same, hs6_r11]
                  simpa [hcnd] using fptoui64_branchless_exact va z htu hrng.1 hrng.2
                · rename_i hcnd
                  rw [hs6_r10]
                  simpa [hcnd] using fptoui64_branchless_exact va z htu hrng.1 hrng.2
              · exact ⟨(_, ()), hwp _, .cons ⟨by decide, rfl⟩ .nil⟩
        · delta x64EmitFptoui64Ins x64EmitFptosi64Ins.match_1 at hc
          dsimp only at hc
          rw [dif_neg_p hn8, dif_neg_p hn16, dif_neg_p hn32, dif_neg_p hn64] at hc
          cases hc

end F64Specs

end LeanQbe.T.Amd64
