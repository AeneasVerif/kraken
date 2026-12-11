module

public import LeanQbe.T.Amd64.IselVecAvx2Lemmas
import LeanQbe.T.Logic.PeelTactics

/-!
# SysV x64 AVX-512F `v8f64` Soundness (`IselVecAvx512Lemmas`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `x64Mach.FallsTo` soundness for:
* EVEX-512 `v8f64` `.fadd` (`vaddpd`), `.fsub` (`vsubpd`), `.fmul` (`vmulpd`), `.ffma`
  (`vfmadd231pd`), `.fabs`, `.fneg`, `.and` (`vpandq`), and `.xor` (`vpxorq`).
* EVEX-512 `mkpair` / `unpair` bridges between `v4f64` and `v8f64` (`vinsertf64x4`/`vextractf64x4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open scoped LeanQbe.T.BvHom

/-! ## 1. `v8f64` Bit-Layout & Packed-Op Helpers -/

private theorem regMm_beq_self (r : RegMm) : (r == r) = true := by
  cases r <;> rfl

private theorem vecHolds_v4f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 2 f64)}
    (h : (x64Mach.getVec s vr).setWidth 256 = toBits (Ty.vec 2 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 2 f64) (.vec vr) v :=
  ⟨by decide, h⟩

private theorem vecHolds_v8f64_of_setWidth {s : MachineData} {vr : RegMm} {v : Val (Ty.vec 3 f64)}
    (h : (x64Mach.getVec s vr).setWidth 512 = toBits (Ty.vec 3 f64) v) :
    x64Mach.PDstHolds s (Ty.vec 3 f64) (.vec vr) v :=
  ⟨by decide, h⟩

private theorem toBits_v8f64_eq_append (lo hi : Val (Ty.vec 2 f64)) :
    toBits (Ty.vec 3 f64) (lo, hi) = toBits (Ty.vec 2 f64) hi ++ toBits (Ty.vec 2 f64) lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [Ty.vec, toBits, BitVec.getLsbD_cast, BitVec.getLsbD_append]

private theorem packedBinOp64_step {n : Nat} (f : BitVec 64 → BitVec 64 → BitVec 64)
    (hi1 hi2 : BitVec n) (lo1 lo2 : BitVec 64) :
    BitVec.packedBinOp 64 f (hi1 ++ lo1) (hi2 ++ lo2) =
      (BitVec.packedBinOp 64 f hi1 hi2 ++ f lo1 lo2).cast (by omega) := by
  have ht : ∀ (a : BitVec n) (b : BitVec 64), (a ++ b).take 64 = b := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, BitVec.getLsbD_append, hi]
  have hd : ∀ (a : BitVec n) (b : BitVec 64), (a ++ b).drop 64 = a.cast (by omega) := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.drop, BitVec.getLsbD_append, show ¬(64 + i < 64) by omega,
      show 64 + i - 64 = i by omega, show i < n by omega]
  have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (x y : BitVec m1),
      BitVec.packedBinOp 64 f (x.cast h) (y.cast h) = (BitVec.packedBinOp 64 f x y).cast h := by
    intro m1 m2 h x y; subst h; rfl
  conv => lhs; unfold BitVec.packedBinOp
  simp only [dite_eq_right (by omega : ¬(64 = 0 ∨ n + 64 < 64))]
  rw [ht, ht, hd, hd, hcast (by omega : n = n + 64 - 64)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, hi, decide_true, Bool.true_and]
  rw [show BitVec.append = HAppend.hAppend from rfl]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]

private theorem packedTerOp64_step {n : Nat}
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (hi1 hi2 hi3 : BitVec n) (lo1 lo2 lo3 : BitVec 64) :
    BitVec.packedTerOp 64 f (hi1 ++ lo1) (hi2 ++ lo2) (hi3 ++ lo3) =
      (BitVec.packedTerOp 64 f hi1 hi2 hi3 ++ f lo1 lo2 lo3).cast (by omega) := by
  have ht : ∀ (a : BitVec n) (b : BitVec 64), (a ++ b).take 64 = b := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.take, BitVec.getLsbD_append, hi]
  have hd : ∀ (a : BitVec n) (b : BitVec 64), (a ++ b).drop 64 = a.cast (by omega) := by
    intro a b; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.drop, BitVec.getLsbD_append, show ¬(64 + i < 64) by omega,
      show 64 + i - 64 = i by omega, show i < n by omega]
  have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (x y z : BitVec m1),
      BitVec.packedTerOp 64 f (x.cast h) (y.cast h) (z.cast h) =
        (BitVec.packedTerOp 64 f x y z).cast h := by
    intro m1 m2 h x y z; subst h; rfl
  conv => lhs; unfold BitVec.packedTerOp
  simp only [dite_eq_right (by omega : ¬(64 = 0 ∨ n + 64 < 64))]
  rw [ht, ht, ht, hd, hd, hd, hcast (by omega : n = n + 64 - 64)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, hi, decide_true, Bool.true_and]
  rw [show BitVec.append = HAppend.hAppend from rfl]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_cast]

private theorem toBits_v8f64_flat (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    toBits (Ty.vec 3 f64) (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) =
      ((((((((0#0 ++ x7) ++ x6) ++ x5) ++ x4) ++ x3) ++ x2) ++ x1) ++ x0).cast (by decide) := by
  have h4 : ∀ a0 a1 a2 a3 : BitVec 64,
      toBits (Ty.vec 2 f64) ((a0, a1), (a2, a3)) =
        ((((0#0 ++ a3) ++ a2) ++ a1) ++ a0).cast (by decide) := by
    intro a0 a1 a2 a3; bv_bit_grind [Ty.vec, toBits]
  rw [toBits_v8f64_eq_append, h4 x0 x1 x2 x3, h4 x4 x5 x6 x7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsz : (Ty.vec 2 f64).size = 256 := rfl
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, hsz]
  by_cases c1 : i < 64
  · simp [c1, show i < 256 by omega]
  · by_cases c2 : i < 128
    · simp [c1, show i < 256 by omega, show i - 64 < 64 by omega]
    · by_cases c3 : i < 192
      · simp [c1, show i < 256 by omega, show ¬(i - 64 < 64) by omega,
          show i - 64 - 64 < 64 by omega]
      · by_cases c4 : i < 256
        · simp [c1, c4, show ¬(i - 64 < 64) by omega, show ¬(i - 64 - 64 < 64) by omega,
            show i - 64 - 64 - 64 < 64 by omega]
        · by_cases c5 : i < 320
          · simp [c1, c4, show ¬(i - 64 < 64) by omega, show ¬(i - 64 - 64 < 64) by omega,
              show ¬(i - 64 - 64 - 64 < 64) by omega, show i - 64 - 64 - 64 - 64 = i - 256 by omega,
              show i - 256 < 64 by omega]
          · by_cases c6 : i < 384
            · simp [c1, c4, show ¬(i - 64 < 64) by omega,
                show ¬(i - 64 - 64 < 64) by omega, show ¬(i - 64 - 64 - 64 < 64) by omega,
                show ¬(i - 64 - 64 - 64 - 64 < 64) by omega,
                show i - 64 - 64 - 64 - 64 - 64 = i - 256 - 64 by omega,
                show ¬(i - 256 < 64) by omega, show i - 256 - 64 < 64 by omega]
            · by_cases c7 : i < 448
              · simp [c1, c4, show ¬(i - 64 < 64) by omega,
                  show ¬(i - 64 - 64 < 64) by omega, show ¬(i - 64 - 64 - 64 < 64) by omega,
                  show ¬(i - 64 - 64 - 64 - 64 < 64) by omega,
                  show ¬(i - 64 - 64 - 64 - 64 - 64 < 64) by omega,
                  show i - 64 - 64 - 64 - 64 - 64 - 64 = i - 256 - 64 - 64 by omega,
                  show ¬(i - 256 < 64) by omega, show ¬(i - 256 - 64 < 64) by omega,
                  show i - 256 - 64 - 64 < 64 by omega]
              · simp [c1, c4, show ¬(i - 64 < 64) by omega,
                  show ¬(i - 64 - 64 < 64) by omega, show ¬(i - 64 - 64 - 64 < 64) by omega,
                  show ¬(i - 64 - 64 - 64 - 64 < 64) by omega,
                  show ¬(i - 64 - 64 - 64 - 64 - 64 < 64) by omega,
                  show ¬(i - 64 - 64 - 64 - 64 - 64 - 64 < 64) by omega,
                  show i - 64 - 64 - 64 - 64 - 64 - 64 - 64 = i - 256 - 64 - 64 - 64 by omega,
                  show ¬(i - 256 < 64) by omega, show ¬(i - 256 - 64 < 64) by omega,
                  show ¬(i - 256 - 64 - 64 < 64) by omega, show i - 256 - 64 - 64 - 64 < 64 by omega]

private theorem packedBinOp64_v8f64 (f : BitVec 64 → BitVec 64 → BitVec 64)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) :
    BitVec.packedBinOp 64 f
      (toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))))
      (toBits (Ty.vec 3 f64) (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7)))) =
    toBits (Ty.vec 3 f64)
      (((f a0 b0, f a1 b1), (f a2 b2, f a3 b3)), ((f a4 b4, f a5 b5), (f a6 b6, f a7 b7))) := by
  rw [toBits_v8f64_flat, toBits_v8f64_flat, toBits_v8f64_flat]
  have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (x y : BitVec m1),
      BitVec.packedBinOp 64 f (x.cast h) (y.cast h) = (BitVec.packedBinOp 64 f x y).cast h := by
    intro m1 m2 h x y; subst h; rfl
  have h0 : BitVec.packedBinOp 64 f 0#0 0#0 = 0#0 := by
    unfold BitVec.packedBinOp; rfl
  rw [hcast, packedBinOp64_step, packedBinOp64_step, packedBinOp64_step, packedBinOp64_step,
    packedBinOp64_step, packedBinOp64_step, packedBinOp64_step, packedBinOp64_step, h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]

private theorem packedTerOp64_v8f64 (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) :
    BitVec.packedTerOp 64 f
      (toBits (Ty.vec 3 f64) (((c0, c1), (c2, c3)), ((c4, c5), (c6, c7))))
      (toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))))
      (toBits (Ty.vec 3 f64) (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7)))) =
    toBits (Ty.vec 3 f64)
      (((f c0 a0 b0, f c1 a1 b1), (f c2 a2 b2, f c3 a3 b3)),
       ((f c4 a4 b4, f c5 a5 b5), (f c6 a6 b6, f c7 a7 b7))) := by
  rw [toBits_v8f64_flat, toBits_v8f64_flat, toBits_v8f64_flat, toBits_v8f64_flat]
  have hcast : ∀ {m1 m2 : Nat} (h : m1 = m2) (x y z : BitVec m1),
      BitVec.packedTerOp 64 f (x.cast h) (y.cast h) (z.cast h) =
        (BitVec.packedTerOp 64 f x y z).cast h := by
    intro m1 m2 h x y z; subst h; rfl
  have h0 : BitVec.packedTerOp 64 f 0#0 0#0 0#0 = 0#0 := by
    unfold BitVec.packedTerOp; rfl
  rw [hcast, packedTerOp64_step, packedTerOp64_step, packedTerOp64_step, packedTerOp64_step,
    packedTerOp64_step, packedTerOp64_step, packedTerOp64_step, packedTerOp64_step, h0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]

private theorem x64Splat512_eq_toBits (x : BitVec 64) :
    x64Splat512 x = toBits (Ty.vec 3 f64) (((x, x), (x, x)), ((x, x), (x, x))) := by
  have h256 : x64Splat256 x = toBits (Ty.vec 2 f64) ((x, x), (x, x)) := by
    bv_bit_grind [x64Splat256, Ty.vec, toBits]
  rw [toBits_v8f64_eq_append, ← h256]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [x64Splat512, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h : i < 256
  · simp [h]
  · simp [h, show i - 256 < 256 by omega, show i - 256 < 512 by omega]

/-! ## 2. `v8f64` Staging & Single-Instruction FallsTo Helpers -/

private theorem x64StageV8F64_wp [Host] (tmp : RegMm)
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)}
    {va : Val (Ty.vec 3 f64)} {la : List Instr} {ra : RegMm} {s : MachineData}
    (hst : x64StageV8F64Ins tmp pa = some (la, ra))
    (hpaV : ∀ vr ∈ pargVecs pa, vr ∉ x64VecScratch)
    (hha : x64Mach.PArgHolds s (Ty.vec 3 f64) pa va) :
    ((ra ∉ x64VecScratch) ∨ ra = tmp) ∧
    @Program.wp _ (emitClean la)
      (fun s' => s'.dmem = s.dmem ∧ s'.status = s.status ∧
        (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ≠ tmp → s'.zmms.get512 vr = s.zmms.get512 vr) ∧
        s'.zmms.get512 ra = toBits (Ty.vec 3 f64) va)
      (fun _ _ => False) s := by
  cases pa with
  | vec vr =>
    dsimp only [x64StageV8F64Ins] at hst; simp only [Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    refine ⟨Or.inl (hpaV vr (by simp [pargVecs])), ?_⟩
    simp only [emitClean_nil]
    exact Program.wp_nil ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      by have h2 : (s.zmms.get512 vr).setWidth 512 = toBits (Ty.vec 3 f64) va := hha.2
         rwa [BitVec.setWidth_eq] at h2⟩
  | imm ca =>
    dsimp only [x64StageV8F64Ins] at hst
    cases hv : x64VmoviWithIns .mm14 .w512 tmp ((toBits (Ty.vec 3 f64) ca).setWidth 512) with
    | none => rw [hv] at hst; cases hst
    | some ci =>
      rw [hv] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      rcases hst with ⟨rfl, rfl⟩; rcases hha with rfl
      refine ⟨Or.inr rfl, Program.wp.mono (x64VmoviWith_w512_only_vd hv s) ?_⟩
      rintro s' ⟨hd, hs, hg, hv', hvd⟩
      exact ⟨hd, hs, hg, hv', by
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hvd
        exact hvd.trans (BitVec.setWidth_eq (toBits (Ty.vec 3 f64) ca))⟩
  | gpr _ => dsimp only [x64StageV8F64Ins] at hst; cases hst

private theorem vmovdqu32_512_reg_fallsTo [Host] (d s0 : RegMm) (st : MachineData) :
    Directive.FallsTo (x64Avx .w512 (.vmovdqu32 (.avx (.zmm d)) (.avx (.zmm s0)))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d) (st.zmms.get512 s0)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
  rw [BitVec.setWidth_eq]; exact hk _ rfl

private theorem vmovups256_reg_fallsTo [Host] (d s0 : RegMm) (st : MachineData) :
    Directive.FallsTo (x64Avx .w256 (.vmovups (.avx (.ymm d)) (.avx (.ymm s0)))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
        ((st.zmms.get512 s0).setWidth 256)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg]
  rw [RegZmms.get_eq_setWidth]; exact hk _ rfl

private theorem vinsertf64x4_1_fallsTo [Host] (d r1 r2 : RegMm) (st : MachineData) :
    Directive.FallsTo
      (x64Avx .w512 (.vinsertf64x4 (.zmm d) (.zmm r1) (.avx (.ymm r2)) (.int64 1))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
        ((st.zmms.get512 r2).setWidth 256 ++ (st.zmms.get512 r1).setWidth 256)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg, ConstExpr.interp!]
  have hbit : (Int64.toBitVec 1).getLsbD 0 = true := by decide
  simp only [hbit, ↓reduceIte]
  rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
  dsimp only [AvxReg.base, AvxWidth.bits]
  have hjoin :
      (((st.zmms.get512 r2).setWidth 256).setWidth 512 <<< 256) |||
        ((st.zmms.get512 r1).extractLsb' 0 256).setWidth 512 =
      ((st.zmms.get512 r2).setWidth 256 ++ (st.zmms.get512 r1).setWidth 256) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      Nat.zero_add]
    by_cases h : i < 256
    · simp [h]
    · simp [h, show i - 256 < 256 by omega, show i - 256 < 512 by omega]
  rw [BitVec.setWidth_eq, hjoin]
  exact hk _ rfl

private theorem vextractf64x4_1_fallsTo [Host] (d rs : RegMm) (st : MachineData) :
    Directive.FallsTo
      (x64Avx .w512 (.vextractf64x4 (.avx (.ymm d)) (.zmm rs) (.int64 1))) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.ymm d)
        ((st.zmms.get512 rs).extractLsb' 256 256)) }) := by
  intro _ p next jmp P hk; simp only [t_step_simp]
  dsimp only [AvxOperation.interp, MachineData.setAvx, MachineData.setAvxReg, ConstExpr.interp!]
  have hbit : (Int64.toBitVec 1).getLsbD 0 = true := by decide
  simp only [hbit, ↓reduceIte]
  rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
  rw [BitVec.setWidth_eq]; exact hk _ rfl

/-! ## 3. EVEX-512 `v8f64` Arithmetic (`vaddpd`/`vsubpd`/`vmulpd`/`vfmadd231pd`) & `fabs`/`fneg` -/

public theorem x64EmitV8F64Bin_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64}
    {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (mk : RegMm → RegMm → RegMm → Instr)
    (sem : BitVec 64 → BitVec 64 → BitVec 64)
    (hstep : ∀ d s1 s2 st, Directive.FallsTo (.instr (mk d s1 s2)) st
      (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
        (BitVec.packedBinOp 64 sem (st.zmms.get512 s1) (st.zmms.get512 s2))) }))
    (hbridge : P ((((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)),
                   ((sem a4 b4, sem a5 b5), (sem a6 b6, sem a7 b7))), ()))
    (hc : x64EmitV8F64BinIns vd pa pb mk = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64, Ty.vec 3 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64, Ty.vec 3 f64])
      (pa, pb, ()) ((((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))),
                    (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV8F64BinIns] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra⟩; rcases prb with ⟨lb, rb⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _⟩⟩
  have ⟨hra, hwa⟩ := x64StageV8F64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_2_1 pa pb vr hr)) hha
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 3 f64) pb
      (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))) := by
    cases pb with
    | vec vr =>
      have hvr := ne_of_not_mem_x64VecScratch
        (hpaV vr (pargVecs_sub_2_2 pa (.vec vr) vr (by simp [pargVecs])))
      exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
    | imm _ => exact hhb
    | gpr _ => cases hhb
  have ⟨_, hwb⟩ := x64StageV8F64_wp .mm15 hlb
    (fun vr hr => hpaV vr (pargVecs_sub_2_2 pa pb vr hr)) hhb1
  refine Program.wp.append hwb ?_
  rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
  refine Program.wp.mono (Directive.FallsTo.wp (hstep vd ra rb s2)) ?_
  rintro s' rfl
  have hne15 : ra ≠ .mm15 := by
    rcases hra with hns | rfl
    · exact (ne_of_not_mem_x64VecScratch hns).2
    · decide
  refine ⟨⟨⟨((((sem a0 b0, sem a1 b1), (sem a2 b2, sem a3 b3)),
              ((sem a4 b4, sem a5 b5), (sem a6 b6, sem a7 b7))), ()),
    hbridge, .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd2.trans hd1⟩, ?_⟩
  · dsimp only [x64Mach]
    rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hv2 ra hne15, hra1, hrb2]
    exact packedBinOp64_v8f64 sem a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  · refine vecFrame_upd
      (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
        (hg1 r (ne_of_not_mem_x64Scratch hr).1))
      (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hvr
        dsimp only
        rw [RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1), hv2 vr hvr.2.2, hv1 vr hvr.2.1])
      (Or.inr (hs2.trans hs1))

public theorem x64EmitV8F64Fma_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {va vb vc : Val (Ty.vec 3 f64)} {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV8F64FmaIns vd pa pb pc = some (c, clob))
    (hdV : vd ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64]) (pa, pb, pc, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64])
      (pa, pb, pc, ()) (va, vb, vc, ()))
    (hwp : (OpCode.ffma (Ty.vec 3 f64)).wp (va, vb, vc, ()) P) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  have hP : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64),
      (OpCode.ffma (Ty.vec 3 f64)).wp
        ((((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))),
         (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))),
         (((c0, c1), (c2, c3)), ((c4, c5), (c6, c7))), ()) P →
      P ((((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
           (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)),
          ((sseFma231_64 c4 a4 b4, sseFma231_64 c5 a5 b5),
           (sseFma231_64 c6 a6 b6, sseFma231_64 c7 a7 b7))), ()) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 hw
    dsimp only [OpCode.wp, liftFloatRel3, Ty.isFloatTree, Fmt.format] at hw
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
    have h0 := sseFma231_64_wp a0 b0 c0 _ hw
    have h1 := sseFma231_64_wp a1 b1 c1 _ h0
    have h2 := sseFma231_64_wp a2 b2 c2 _ h1
    have h3 := sseFma231_64_wp a3 b3 c3 _ h2
    have h4 := sseFma231_64_wp a4 b4 c4 _ h3
    have h5 := sseFma231_64_wp a5 b5 c5 _ h4
    have h6 := sseFma231_64_wp a6 b6 c6 _ h5
    exact sseFma231_64_wp a7 b7 c7 _ h6
  dsimp only [x64EmitV8F64FmaIns] at hc
  peel1 hc => pra hla; peel1 hc => prb hlb
  rcases pra with ⟨la, ra0⟩; rcases prb with ⟨lb, rb0⟩
  rcases hhold with _ | ⟨hha, _ | ⟨hhb, _ | ⟨hhc, _⟩⟩⟩
  have hneVd := ne_of_not_mem_x64VecScratch hdV
  have ⟨hra0, hwa⟩ := x64StageV8F64_wp .mm14 hla
    (fun vr hr => hpaV vr (pargVecs_sub_3_1 pa pb pc vr hr)) hha
  have hne15 : ra0 ≠ .mm15 := by
    rcases hra0 with hns | rfl; exact (ne_of_not_mem_x64VecScratch hns).2; decide
  have hstageAB : @Program.wp h (emitClean (la ++ lb))
      (fun s2 => s2.dmem = s.dmem ∧ s2.status = s.status ∧
        (∀ r, r ≠ .r10 → s2.regs.get64 r = s.regs.get64 r) ∧
        (∀ vr, vr ∉ x64VecScratch → s2.zmms.get512 vr = s.zmms.get512 vr) ∧
        s2.zmms.get512 ra0 = toBits (Ty.vec 3 f64) va ∧
        s2.zmms.get512 rb0 = toBits (Ty.vec 3 f64) vb)
      (fun _ _ => False) s := by
    rw [emitClean_append]
    refine Program.wp.append hwa ?_
    rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
    have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 3 f64) pb vb := by
      cases pb with
      | vec vr =>
        have hvr := ne_of_not_mem_x64VecScratch
          (hpaV vr (pargVecs_sub_3_2 pa (.vec vr) pc vr (by simp [pargVecs])))
        exact ⟨hhb.1, by dsimp only [x64Mach]; rw [hv1 vr hvr.1]; exact hhb.2⟩
      | imm _ => exact hhb
      | gpr _ => cases hhb
    have ⟨_, hwb⟩ := x64StageV8F64_wp .mm15 hlb
      (fun vr hr => hpaV vr (pargVecs_sub_3_2 pa pb pc vr hr)) hhb1
    refine Program.wp.mono hwb ?_
    rintro s2 ⟨hd2, hs2, hg2, hv2, hrb2⟩
    refine ⟨hd2.trans hd1, hs2.trans hs1, fun r hr => (hg2 r hr).trans (hg1 r hr),
      fun vr hvr => by
        have hv := ne_of_not_mem_x64VecScratch hvr
        rw [hv2 vr hv.2, hv1 vr hv.1],
      by rw [hv2 ra0 hne15, hra1], hrb2⟩
  have hfmaStep : ∀ (d s1 s2 : RegMm) (st : MachineData),
      Directive.FallsTo (x64Avx .w512 (.vfmadd231pd (.zmm d) (.zmm s1) (.avx (.zmm s2)))) st
        (fun st' => st' = { st with zmms := (st.zmms.set (.zmm d)
          (BitVec.packedTerOp 64 sseFma231_64 (st.zmms.get512 d)
            (st.zmms.get512 s1) (st.zmms.get512 s2))) }) := by
    intro d s1 s2 st _ p next jmp Q hk; simp only [t_step_simp]
    dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
    rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
    dsimp only [AvxReg.base, AvxWidth.bits]
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
    exact hk _ rfl
  rcases va with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases vb with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  rcases vc with ⟨⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩, ⟨⟨c4, c5⟩, ⟨c6, c7⟩⟩⟩
  have hP' := hP a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 hwp
  have hsave_wp : ∀ (s2 : MachineData),
      s2.zmms.get512 ra0 = toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))) →
      s2.zmms.get512 rb0 = toBits (Ty.vec 3 f64) (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))) →
      let sa := if ra0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm14)) (.avx (.zmm vd)))] else []
      let ra := if ra0 == vd then .mm14 else ra0
      let sb := if rb0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm15)) (.avx (.zmm vd)))] else []
      let rb := if rb0 == vd then .mm15 else rb0
      ra ≠ vd ∧ rb ≠ vd ∧
      @Program.wp h (emitClean (sa ++ sb))
        (fun s4 => s4.dmem = s2.dmem ∧ s4.status = s2.status ∧
          (∀ r, s4.regs.get64 r = s2.regs.get64 r) ∧
          (∀ vr, vr ∉ x64VecScratch → s4.zmms.get512 vr = s2.zmms.get512 vr) ∧
          s4.zmms.get512 ra = toBits (Ty.vec 3 f64) (((a0, a1), (a2, a3)), ((a4, a5), (a6, a7))) ∧
          s4.zmms.get512 rb = toBits (Ty.vec 3 f64) (((b0, b1), (b2, b3)), ((b4, b5), (b6, b7))))
        (fun _ _ => False) s2 := by
    intro s2 hra2 hrb2
    by_cases ha : ra0 = vd <;> by_cases hb : rb0 = vd
    · rw [ha] at hra2; rw [hb] at hrb2
      simp only [ha, hb, regMm_beq_self, ↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
      refine ⟨hneVd.1.symm, hneVd.2.symm, ?_⟩
      refine Program.wp.cons (Directive.FallsTo.wp (vmovdqu32_512_reg_fallsTo .mm14 vd s2)) ?_
      rintro s3 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (vmovdqu32_512_reg_fallsTo .mm15 vd _)) ?_
      rintro s4 rfl
      refine ⟨rfl, rfl, fun _ => rfl, fun vr hvr => by
        have hv := ne_of_not_mem_x64VecScratch hvr
        rw [RegZmms.get512_set_zmm_of_ne _ hv.2.symm, RegZmms.get512_set_zmm_of_ne _ hv.1.symm],
        by rw [RegZmms.get512_set_zmm_of_ne _ (by decide), RegZmms.get512_set_zmm_same, hra2],
        by rw [RegZmms.get512_set_zmm_same, RegZmms.get512_set_zmm_of_ne _ hneVd.1.symm, hrb2]⟩
    · rw [ha] at hra2
      simp only [ha, regMm_beq_self, regMm_beq_false hb, ↓reduceIte, Bool.false_eq_true,
        List.append_nil, emitClean_cons, emitClean_nil]
      refine ⟨hneVd.1.symm, hb, ?_⟩
      refine Program.wp.mono (Directive.FallsTo.wp (vmovdqu32_512_reg_fallsTo .mm14 vd s2)) ?_
      rintro s4 rfl
      refine ⟨rfl, rfl, fun _ => rfl, fun vr hvr => by
        have hv := ne_of_not_mem_x64VecScratch hvr
        rw [RegZmms.get512_set_zmm_of_ne _ hv.1.symm],
        by rw [RegZmms.get512_set_zmm_same, hra2], ?_⟩
      have hrb14 : rb0 ≠ .mm14 := by
        cases pb with
        | vec vr =>
          dsimp only [x64StageV8F64Ins] at hlb; simp only [Option.some.injEq, Prod.mk.injEq] at hlb
          rcases hlb with ⟨_, rfl⟩
          exact (ne_of_not_mem_x64VecScratch (hpaV vr (pargVecs_sub_3_2 pa (.vec vr) pc vr (by simp [pargVecs])))).1
        | imm _ =>
          dsimp only [x64StageV8F64Ins] at hlb
          cases hv : x64VmoviWithIns .mm14 .w512 .mm15 _ with
          | none => rw [hv] at hlb; cases hlb
          | some _ => rw [hv] at hlb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlb
                      rcases hlb with ⟨_, rfl⟩; decide
        | gpr _ => dsimp only [x64StageV8F64Ins] at hlb; cases hlb
      rw [RegZmms.get512_set_zmm_of_ne _ hrb14.symm, hrb2]
    · rw [hb] at hrb2
      simp only [hb, regMm_beq_self, regMm_beq_false ha, ↓reduceIte, Bool.false_eq_true,
        List.nil_append, emitClean_cons, emitClean_nil]
      refine ⟨ha, hneVd.2.symm, ?_⟩
      refine Program.wp.mono (Directive.FallsTo.wp (vmovdqu32_512_reg_fallsTo .mm15 vd s2)) ?_
      rintro s4 rfl
      refine ⟨rfl, rfl, fun _ => rfl, fun vr hvr => by
        have hv := ne_of_not_mem_x64VecScratch hvr
        rw [RegZmms.get512_set_zmm_of_ne _ hv.2.symm],
        by rw [RegZmms.get512_set_zmm_of_ne _ hne15.symm, hra2],
        by rw [RegZmms.get512_set_zmm_same, hrb2]⟩
    · simp only [regMm_beq_false ha, regMm_beq_false hb, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, emitClean_nil]
      exact ⟨ha, hb, Program.wp_nil ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, hra2, hrb2⟩⟩
  cases pc with
  | gpr _ => cases hc
  | vec vc =>
    by_cases hcv : vc = vd
    · rw [hcv] at hc hhc
      simp only [regMm_beq_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      apply vecFallsTo_of_wp
      rw [emitClean_append]
      refine Program.wp.append hstageAB ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (hfmaStep vd ra0 rb0 s2)) ?_
      rintro s' rfl
      refine ⟨⟨⟨((((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
                   (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)),
                  ((sseFma231_64 c4 a4 b4, sseFma231_64 c5 a5 b5),
                   (sseFma231_64 c6 a6 b6, sseFma231_64 c7 a7 b7))), ()),
        hP', .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd2⟩,
        vecFrame_upd (fun r hr => hg2 r (ne_of_not_mem_x64Scratch hr).1)
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
            have hns : vr ∉ x64VecScratch := by simp [x64VecScratch, hvr.2.1, hvr.2.2.1]
            dsimp only; rw [RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1), hv2 vr hns])
          (Or.inr hs2)⟩
      dsimp only [x64Mach]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hv2 vd hdV,
        show s.zmms.get512 vd = toBits (Ty.vec 3 f64) (((c0, c1), (c2, c3)), ((c4, c5), (c6, c7)))
          from by have h2 : (s.zmms.get512 vd).setWidth 512 = _ := hhc.2; rwa [BitVec.setWidth_eq] at h2,
        hra2, hrb2]
      exact packedTerOp64_v8f64 sseFma231_64 c0 c1 c2 c3 c4 c5 c6 c7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    · simp only [regMm_beq_false hcv, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      have hvcNotScr : vc ∉ x64VecScratch :=
        hpaV vc (pargVecs_sub_3_3 pa pb (.vec vc) vc (by simp [pargVecs]))
      apply vecFallsTo_of_wp
      have hfst : ∀ {α β : Type} (b : Bool) (x y : α × β),
          (if b then x else y).1 = if b then x.1 else y.1 := fun b _ _ => by cases b <;> rfl
      have hsnd : ∀ {α β : Type} (b : Bool) (x y : α × β),
          (if b then x else y).2 = if b then x.2 else y.2 := fun b _ _ => by cases b <;> rfl
      simp only [hfst, hsnd]
      rw [show (la ++ lb ++ (if ra0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm14)) (.avx (.zmm vd)))] else []) ++
          (if rb0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm15)) (.avx (.zmm vd)))] else []) ++
          [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm vd)) (.avx (.zmm vc))),
           x64AvxI .w512 (.vfmadd231pd (.zmm vd) (.zmm (if ra0 == vd then .mm14 else ra0))
             (.avx (.zmm (if rb0 == vd then .mm15 else rb0))))]) =
          (la ++ lb) ++ (((if ra0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm14)) (.avx (.zmm vd)))] else []) ++
          (if rb0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm15)) (.avx (.zmm vd)))] else [])) ++
          [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm vd)) (.avx (.zmm vc))),
           x64AvxI .w512 (.vfmadd231pd (.zmm vd) (.zmm (if ra0 == vd then .mm14 else ra0))
             (.avx (.zmm (if rb0 == vd then .mm15 else rb0))))]) by simp [List.append_assoc]]
      rw [emitClean_append, emitClean_append]
      refine Program.wp.append (by rw [← emitClean_append]; exact hstageAB) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
      obtain ⟨hraNe, hrbNe, hsw⟩ := hsave_wp s2 hra2 hrb2
      rw [emitClean_append]
      refine Program.wp.append hsw ?_
      rintro s4 ⟨hd4, hs4, hg4, hv4, hra4, hrb4⟩
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (vmovdqu32_512_reg_fallsTo vd vc s4)) ?_
      rintro s5 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (hfmaStep vd _ _ _)) ?_
      rintro s' rfl
      refine ⟨⟨⟨((((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
                   (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)),
                  ((sseFma231_64 c4 a4 b4, sseFma231_64 c5 a5 b5),
                   (sseFma231_64 c6 a6 b6, sseFma231_64 c7 a7 b7))), ()),
        hP', .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd4.trans hd2⟩,
        vecFrame_upd (fun r hr => (hg4 r).trans (hg2 r (ne_of_not_mem_x64Scratch hr).1))
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
            have hns : vr ∉ x64VecScratch := by simp [x64VecScratch, hvr.2.1, hvr.2.2.1]
            dsimp only
            rw [RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1),
              RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1), hv4 vr hns, hv2 vr hns])
          (Or.inr (hs4.trans hs2))⟩
      dsimp only [x64Mach]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, RegZmms.get512_set_zmm_same,
        RegZmms.get512_set_zmm_of_ne _ hraNe.symm, RegZmms.get512_set_zmm_of_ne _ hrbNe.symm,
        hv4 vc hvcNotScr, hv2 vc hvcNotScr,
        show s.zmms.get512 vc = toBits (Ty.vec 3 f64) (((c0, c1), (c2, c3)), ((c4, c5), (c6, c7)))
          from by have h2 : (s.zmms.get512 vc).setWidth 512 = _ := hhc.2; rwa [BitVec.setWidth_eq] at h2,
        hra4, hrb4]
      exact packedTerOp64_v8f64 sseFma231_64 c0 c1 c2 c3 c4 c5 c6 c7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  | imm cc =>
    peel1 hc => lc hlc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    rcases hhc with rfl
    apply vecFallsTo_of_wp
    have hfst : ∀ {α β : Type} (b : Bool) (x y : α × β),
        (if b then x else y).1 = if b then x.1 else y.1 := fun b _ _ => by cases b <;> rfl
    have hsnd : ∀ {α β : Type} (b : Bool) (x y : α × β),
        (if b then x else y).2 = if b then x.2 else y.2 := fun b _ _ => by cases b <;> rfl
    simp only [hfst, hsnd]
    rw [show (la ++ lb ++ (if ra0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm14)) (.avx (.zmm vd)))] else []) ++
        (if rb0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm15)) (.avx (.zmm vd)))] else []) ++ lc ++
        [x64AvxI .w512 (.vfmadd231pd (.zmm vd) (.zmm (if ra0 == vd then .mm14 else ra0))
          (.avx (.zmm (if rb0 == vd then .mm15 else rb0))))]) =
        (la ++ lb) ++ (((if ra0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm14)) (.avx (.zmm vd)))] else []) ++
        (if rb0 == vd then [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm .mm15)) (.avx (.zmm vd)))] else [])) ++
        (lc ++ [x64AvxI .w512 (.vfmadd231pd (.zmm vd) (.zmm (if ra0 == vd then .mm14 else ra0))
          (.avx (.zmm (if rb0 == vd then .mm15 else rb0))))])) by simp [List.append_assoc]]
    rw [emitClean_append, emitClean_append, emitClean_append]
    refine Program.wp.append (by rw [← emitClean_append]; exact hstageAB) ?_
    rintro s2 ⟨hd2, hs2, hg2, hv2, hra2, hrb2⟩
    obtain ⟨hraNe, hrbNe, hsw⟩ := hsave_wp s2 hra2 hrb2
    refine Program.wp.append hsw ?_
    rintro s4 ⟨hd4, hs4, hg4, hv4, hra4, hrb4⟩
    rw [emitClean_append]
    refine Program.wp.append (x64VmoviWith_w512_only_vd hlc s4) ?_
    rintro s5 ⟨hd5, hs5, hg5, hv5, hvd5⟩
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (hfmaStep vd _ _ s5)) ?_
    rintro s' rfl
    refine ⟨⟨⟨((((sseFma231_64 c0 a0 b0, sseFma231_64 c1 a1 b1),
                 (sseFma231_64 c2 a2 b2, sseFma231_64 c3 a3 b3)),
                ((sseFma231_64 c4 a4 b4, sseFma231_64 c5 a5 b5),
                 (sseFma231_64 c6 a6 b6, sseFma231_64 c7 a7 b7))), ()),
      hP', .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd5.trans (hd4.trans hd2)⟩,
      vecFrame_upd (fun r hr =>
        (hg5 r (ne_of_not_mem_x64Scratch hr).1).trans
          ((hg4 r).trans (hg2 r (ne_of_not_mem_x64Scratch hr).1)))
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at hvr
          have hns : vr ∉ x64VecScratch := by simp [x64VecScratch, hvr.2.1, hvr.2.2.1]
          dsimp only
          rw [RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1), hv5 vr hvr.1, hv4 vr hns, hv2 vr hns])
        (Or.inr (hs5.trans (hs4.trans hs2)))⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq,
      show s5.zmms.get512 vd = toBits (Ty.vec 3 f64) (((c0, c1), (c2, c3)), ((c4, c5), (c6, c7)))
        from by rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hvd5
                exact hvd5.trans (BitVec.setWidth_eq _),
      hv5 _ hraNe, hv5 _ hrbNe, hra4, hrb4]
    exact packedTerOp64_v8f64 sseFma231_64 c0 c1 c2 c3 c4 c5 c6 c7 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7

public theorem x64EmitV8F64BitUnary_spec {h : Host} {k : Nat} {vd : RegMm} (isAbs : Bool)
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {va : Val (Ty.vec 3 f64)} {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitV8F64BitUnaryIns vd pa isAbs = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64]) (pa, ()) (va, ()))
    (hwp : (if isAbs then (OpCode.fabs (Ty.vec 3 f64)).wp (va, ()) P
            else (OpCode.fneg (Ty.vec 3 f64)).wp (va, ()) P)) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch) ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64]) (.vec vd, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitV8F64BitUnaryIns] at hc
  peel1 hc => pra hla
  rcases pra with ⟨la, ra⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
  rcases hhold with _ | ⟨hha, _⟩
  have ⟨hra, hwa⟩ := x64StageV8F64_wp .mm14 hla
    (fun vr hr => hpaV vr (by cases pa <;> simp [tupArgVecs, tupFlatMap, pargVecs] at hr ⊢ <;> exact hr)) hha
  have hne15 : ra ≠ .mm15 := by
    rcases hra with hns | rfl; exact (ne_of_not_mem_x64VecScratch hns).2; decide
  rcases va with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  apply vecFallsTo_of_wp
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  refine Program.wp.append hwa ?_
  rintro s1 ⟨hd1, hs1, hg1, hv1, hra1⟩
  have hstep1 : Directive.FallsTo
      (x64Avx .w512 (.vpternlogd (.avx (.zmm .mm15)) (.avx (.zmm .mm15))
        (.avx (.zmm .mm15)) (.int64 0xFF))) s1
      (fun s2 => s2 = { s1 with zmms := (s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)) }) := by
    intro _ p next jmp Q hk; simp only [t_step_simp]
    dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg,
      ConstExpr.interp!]
    rw [show ((Int64.toBitVec 0xFF).take 8) = 0xFF#8 by decide, ternaryLogic_all1]
    exact hk _ rfl
  refine Program.wp.cons (Directive.FallsTo.wp hstep1) ?_
  rintro s2 rfl
  cases isAbs
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwp ⊢
    let s2 : MachineData := { s1 with zmms := s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512) }
    have hstep2 : Directive.FallsTo (x64Avx .w512 (.vpsllq (.zmm .mm15) (.zmm .mm15) (.int64 63))) s2
        (fun s3 => s3 = { s1 with zmms := ((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set (.zmm .mm15)
          (x64Splat512 0x8000000000000000#64)) }) := by
      intro _ p next jmp Q hk; simp only [t_step_simp]
      dsimp only [s2, AvxOperation.interp, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes 64 (fun x =>
          if (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat < 64 then
            x <<< (((ConstExpr.int64 63).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 512) = x64Splat512 0x8000000000000000#64 := mapLanes64_allOnes_shl63_512
      rw [hmap]; exact hk _ rfl
    refine Program.wp.cons (Directive.FallsTo.wp hstep2) ?_
    rintro s3 rfl
    let s3' : MachineData := { s1 with zmms := ((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set
      (.zmm .mm15) (x64Splat512 0x8000000000000000#64)) }
    have hstep3 : Directive.FallsTo (x64Avx .w512 (.vpxorq (.zmm vd) (.zmm ra) (.avx (.zmm .mm15)))) s3'
        (fun s' => s' = { s1 with zmms :=
          (((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set (.zmm .mm15)
            (x64Splat512 0x8000000000000000#64)).set (.zmm vd)
            (s1.zmms.get512 ra ^^^ x64Splat512 0x8000000000000000#64)) }) := by
      intro _ p next jmp Q hk; simp only [t_step_simp]
      dsimp only [s3', AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
      dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_of_ne _ hne15.symm, RegZmms.get512_set_zmm_of_ne _ hne15.symm,
        RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact hk _ rfl
    refine Program.wp.mono (Directive.FallsTo.wp hstep3) ?_
    rintro s' rfl
    have hP' : P ((((a0 ^^^ 0x8000000000000000#64, a1 ^^^ 0x8000000000000000#64),
                    (a2 ^^^ 0x8000000000000000#64, a3 ^^^ 0x8000000000000000#64)),
                   ((a4 ^^^ 0x8000000000000000#64, a5 ^^^ 0x8000000000000000#64),
                    (a6 ^^^ 0x8000000000000000#64, a7 ^^^ 0x8000000000000000#64))), ()) := by
      dsimp only [OpCode.wp, lift1, Ty.isFloatTree, Fmt.width] at hwp
      simpa only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show (1#64 <<< (64 - 1)) = 0x8000000000000000#64 by decide] using hwp
    refine ⟨⟨⟨_, hP', .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd1⟩,
      vecFrame_upd (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.2.2),
            RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.2.2), hv1 vr hvr.2.1])
        (Or.inr hs1)⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hra1, x64Splat512_eq_toBits]
    bv_bit_grind [Ty.vec, toBits]
  · simp only [↓reduceIte] at hwp ⊢
    let s2 : MachineData := { s1 with zmms := s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512) }
    have hstep2 : Directive.FallsTo (x64Avx .w512 (.vpsrlq (.zmm .mm15) (.zmm .mm15) (.int64 1))) s2
        (fun s3 => s3 = { s1 with zmms := ((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set (.zmm .mm15)
          (x64Splat512 0x7FFFFFFFFFFFFFFF#64)) }) := by
      intro _ p next jmp Q hk; simp only [t_step_simp]
      dsimp only [s2, AvxOperation.interp, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth]; dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq]
      have hmap : BitVec.mapLanes 64 (fun x =>
          if (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat < 64 then
            x >>> (((ConstExpr.int64 1).interp! p).toBitVec.take 8).toNat else 0#64)
          (BitVec.allOnes 512) = x64Splat512 0x7FFFFFFFFFFFFFFF#64 := mapLanes64_allOnes_shr1_512
      rw [hmap]; exact hk _ rfl
    refine Program.wp.cons (Directive.FallsTo.wp hstep2) ?_
    rintro s3 rfl
    let s3' : MachineData := { s1 with zmms := ((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set
      (.zmm .mm15) (x64Splat512 0x7FFFFFFFFFFFFFFF#64)) }
    have hstep3 : Directive.FallsTo (x64Avx .w512 (.vpandq (.zmm vd) (.zmm ra) (.avx (.zmm .mm15)))) s3'
        (fun s' => s' = { s1 with zmms :=
          (((s1.zmms.set (.zmm .mm15) (BitVec.allOnes 512)).set (.zmm .mm15)
            (x64Splat512 0x7FFFFFFFFFFFFFFF#64)).set (.zmm vd)
            (s1.zmms.get512 ra &&& x64Splat512 0x7FFFFFFFFFFFFFFF#64)) }) := by
      intro _ p next jmp Q hk; simp only [t_step_simp]
      dsimp only [s3', AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
      rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
      dsimp only [AvxReg.base, AvxWidth.bits]
      rw [RegZmms.get512_set_zmm_of_ne _ hne15.symm, RegZmms.get512_set_zmm_of_ne _ hne15.symm,
        RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact hk _ rfl
    refine Program.wp.mono (Directive.FallsTo.wp hstep3) ?_
    rintro s' rfl
    have hP' : P ((((a0 &&& 0x7FFFFFFFFFFFFFFF#64, a1 &&& 0x7FFFFFFFFFFFFFFF#64),
                    (a2 &&& 0x7FFFFFFFFFFFFFFF#64, a3 &&& 0x7FFFFFFFFFFFFFFF#64)),
                   ((a4 &&& 0x7FFFFFFFFFFFFFFF#64, a5 &&& 0x7FFFFFFFFFFFFFFF#64),
                    (a6 &&& 0x7FFFFFFFFFFFFFFF#64, a7 &&& 0x7FFFFFFFFFFFFFFF#64))), ()) := by
      dsimp only [OpCode.wp, lift1, Ty.isFloatTree, Fmt.width] at hwp
      simpa only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show ~~~(1#64 <<< (64 - 1)) = 0x7FFFFFFFFFFFFFFF#64 by decide] using hwp
    refine ⟨⟨⟨_, hP', .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd1⟩,
      vecFrame_upd (fun r hr => hg1 r (ne_of_not_mem_x64Scratch hr).1)
        (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.2.2),
            RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.2.2), hv1 vr hvr.2.1])
        (Or.inr hs1)⟩
    dsimp only [x64Mach]
    rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hra1, x64Splat512_eq_toBits]
    bv_bit_grind [Ty.vec, toBits]

/-! ## 4. Full `f64` / `v2f64` / `v4f64` / `v8f64` Bitwise `.and` / `.xor` -/

public theorem x64EmitF64VecBitBin512_spec {h : Host} {k : Nat} {t : Ty} (isAnd : Bool)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {c : List Instr} {clob : FlagMask}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitF64VecBitBinIns isAnd pas dsts = some (c, clob))
    (hdV : ∀ vr ∈ tupDstVecs dsts, vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs pas, vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (if isAnd then (OpCode.and t).wp vs P else (OpCode.xor t).wp vs P)) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) (tupDstGprs dsts ++ x64Scratch)
      (tupDstVecs dsts ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  by_cases ht3 : t = Ty.vec 3 f64
  · subst ht3
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨d, ⟨⟩⟩
    rcases vs with ⟨⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩,
                    ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩, ⟨⟩⟩
    cases d with
    | gpr _ => dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc; cases hc
    | vec vd =>
      dsimp only [x64EmitF64VecBitBinIns, f64VecShape?] at hc
      have hxb : ∀ x : BitVec 512,
          x = toBits (Ty.vec 3 f64)
            (((x.extractLsb' 0 64, x.extractLsb' 64 64),
              (x.extractLsb' 128 64, x.extractLsb' 192 64)),
             ((x.extractLsb' 256 64, x.extractLsb' 320 64),
              (x.extractLsb' 384 64, x.extractLsb' 448 64))) := by
        intro x; bv_bit_grind [Ty.vec, toBits]
      cases isAnd
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc hwp
        refine x64EmitV8F64Bin_spec
          (fun d s1 s2 => x64AvxI .w512 (.vpxorq (.zmm d) (.zmm s1) (.avx (.zmm s2))))
          (· ^^^ ·) ?_ hwp hc hpaV hhold
        intro d s1 s2 st _ p next jmp Q hk; simp only [t_step_simp]
        dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
        rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
        dsimp only [AvxReg.base, AvxWidth.bits]
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
        have hxor : ∀ x y : BitVec 512, x ^^^ y = BitVec.packedBinOp 64 (· ^^^ ·) x y := by
          intro x y
          conv => lhs; rw [hxb x, hxb y]
          conv => rhs; rw [hxb x, hxb y]
          rw [packedBinOp64_v8f64]; bv_bit_grind [Ty.vec, toBits]
        rw [hxor]; exact hk _ rfl
      · simp only [↓reduceIte] at hc hwp
        refine x64EmitV8F64Bin_spec
          (fun d s1 s2 => x64AvxI .w512 (.vpandq (.zmm d) (.zmm s1) (.avx (.zmm s2))))
          (· &&& ·) ?_ hwp hc hpaV hhold
        intro d s1 s2 st _ p next jmp Q hk; simp only [t_step_simp]
        dsimp only [AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvxReg]
        rw [RegZmms.get_eq_setWidth, RegZmms.get_eq_setWidth]
        dsimp only [AvxReg.base, AvxWidth.bits]
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
        have hand : ∀ x y : BitVec 512, x &&& y = BitVec.packedBinOp 64 (· &&& ·) x y := by
          intro x y
          conv => lhs; rw [hxb x, hxb y]
          conv => rhs; rw [hxb x, hxb y]
          rw [packedBinOp64_v8f64]; bv_bit_grind [Ty.vec, toBits]
        rw [hand]; exact hk _ rfl
  · exact x64EmitF64VecBitBin_spec isAnd hc hdV hpaV hhold hwp ht3

/-! ## 5. EVEX-512 `mkpair` / `unpair` Bridges (`v4f64 × v4f64 ↔ v8f64`) -/

public theorem x64EmitMkpairV4F64_spec {h : Host} {k : Nat} {vd : RegMm}
    {pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)} {c : List Instr} {clob : FlagMask}
    {va vb : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 3 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitMkpairIns (a := Ty.vec 2 f64) (b := Ty.vec 2 f64)
      (pa, pb, ()) (.vec vd, ()) = some (c, clob))
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 2 f64, Ty.vec 2 f64]) (pa, pb, ()),
      vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 2 f64, Ty.vec 2 f64])
      (pa, pb, ()) (va, vb, ()))
    (hwp : P ((va, vb), ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([vd] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 3 f64])
        (.vec vd, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  change Option.bind (x64StageV4F64Ins .mm14 pa) (fun (la, ra) =>
    Option.bind (x64StageV4F64Ins .mm15 pb) (fun (lb, rb) =>
      some (la ++ lb ++
        [x64AvxI .w512 (.vinsertf64x4 (.zmm vd) (.zmm ra) (.avx (.ymm rb)) (.int64 1))],
        maskNone))) = some (c, clob) at hc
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
  have hhb1 : x64Mach.PArgHolds s1 (Ty.vec 2 f64) pb vb := by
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
  refine Program.wp.mono (Directive.FallsTo.wp (vinsertf64x4_1_fallsTo vd ra rb s2)) ?_
  rintro s' rfl
  have hne15 : ra ≠ .mm15 := by
    rcases hra with hns | rfl; exact (ne_of_not_mem_x64VecScratch hns).2; decide
  refine ⟨⟨⟨((va, vb), ()), hwp, .cons (vecHolds_v8f64_of_setWidth ?_) .nil⟩, hd2.trans hd1⟩,
    vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
        (hg1 r (ne_of_not_mem_x64Scratch hr).1))
      (fun vr hvr => by
        simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hvr
        dsimp only
        rw [RegZmms.get512_set_zmm_of_ne _ (Ne.symm hvr.1), hv2 vr hvr.2.2, hv1 vr hvr.2.1])
      (Or.inr (hs2.trans hs1))⟩
  dsimp only [x64Mach]
  rw [RegZmms.get512_set_zmm_same, BitVec.setWidth_eq, hv2 ra hne15, hra1, hrb2]
  exact (toBits_v8f64_eq_append va vb).symm

public theorem x64EmitUnpairV4F64_spec {h : Host} {k : Nat} {v0 v1 : RegMm}
    {pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)} {c : List Instr} {clob : FlagMask}
    {va0 va1 : Val (Ty.vec 2 f64)} {P : Tup Val [Ty.vec 2 f64, Ty.vec 2 f64] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : x64EmitUnpairIns (a := Ty.vec 2 f64) (b := Ty.vec 2 f64)
      (pa, ()) (.vec v0, .vec v1, ()) = some (c, clob))
    (hdV : ∀ vr ∈ [v0, v1], vr ∉ x64VecScratch)
    (hpaV : ∀ vr ∈ tupArgVecs (ts := [Ty.vec 3 f64]) (pa, ()), vr ∉ x64VecScratch)
    (hhold : TRel (x64Mach.PArgHolds s) (as := [Ty.vec 3 f64]) (pa, ()) ((va0, va1), ()))
    (hwp : P (va0, va1, ())) :
    x64Mach.FallsTo x64CondReads h k (emitClean c) ([] ++ x64Scratch)
      ([v0, v1] ++ x64VecScratch) clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (as := [Ty.vec 2 f64, Ty.vec 2 f64])
        (.vec v0, .vec v1, ()) rvs) ∧ x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64EmitUnpairIns, f64VecShape?] at hc
  by_cases h01 : v0 = v1
  · subst h01; simp [regMm_beq_self] at hc
  · simp only [regMm_beq_false h01, Bool.false_eq_true, ↓reduceIte] at hc
    rcases hhold with _ | ⟨hha, _⟩
    have hv0 := ne_of_not_mem_x64VecScratch (hdV v0 (by simp))
    cases pa with
    | gpr _ => cases hc
    | vec vs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      have hvs := ne_of_not_mem_x64VecScratch (hpaV vs (by simp [tupArgVecs]))
      apply vecFallsTo_of_wp
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (vextractf64x4_1_fallsTo .mm14 vs s)) ?_
      rintro s1 rfl
      refine Program.wp.cons (Directive.FallsTo.wp (vmovups256_reg_fallsTo v0 vs _)) ?_
      rintro s2 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (vmovups256_reg_fallsTo v1 .mm14 _)) ?_
      rintro s' rfl
      have h512 : s.zmms.get512 vs = toBits (Ty.vec 3 f64) (va0, va1) := by
        have h2 : (s.zmms.get512 vs).setWidth 512 = toBits (Ty.vec 3 f64) (va0, va1) := hha.2
        rwa [BitVec.setWidth_eq] at h2
      have hlo : (s.zmms.get512 vs).setWidth 256 = toBits (Ty.vec 2 f64) va0 := by
        rw [h512, toBits_v8f64_eq_append]; bv_bit_grind
      have hhi : (s.zmms.get512 vs).extractLsb' 256 256 = toBits (Ty.vec 2 f64) va1 := by
        rw [h512, toBits_v8f64_eq_append]; bv_bit_grind
      refine ⟨⟨⟨(va0, va1, ()), hwp, .cons (vecHolds_v4f64_of_setWidth ?_)
        (.cons (vecHolds_v4f64_of_setWidth ?_) .nil)⟩, rfl⟩,
        vecFrame_upd (fun _ _ => rfl) (fun vr hvr => by
          simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
            List.not_mem_nil, or_false, not_or] at hvr
          dsimp only
          rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.1),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.1),
            RegZmms.get512_set_ymm_of_ne _ (Ne.symm hvr.2.2.1)]) (Or.inr rfl)⟩
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_ymm_of_ne _ (Ne.symm h01), RegZmms.get512_set_ymm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
          RegZmms.get512_set_ymm_of_ne _ hvs.1.symm, hlo]
      · dsimp only [x64Mach]
        rw [RegZmms.get512_set_ymm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq,
          RegZmms.get512_set_ymm_of_ne _ hv0.1, RegZmms.get512_set_ymm_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512), BitVec.setWidth_eq, hhi]
    | imm ca =>
      peel1 hc => l0 hl0; peel1 hc => l1 hl1
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      rcases hha with rfl
      apply vecFallsTo_of_wp; rw [emitClean_append]
      refine Program.wp.append (x64VmoviWith_w256_only_vd hl0 s) ?_
      rintro s1 ⟨hd1, hs1, hg1, hv1', h0⟩
      refine Program.wp.mono (x64VmoviWith_w256_only_vd hl1 s1) ?_
      rintro s2 ⟨hd2, hs2, hg2, hv2', h1⟩
      refine ⟨⟨⟨(va0, va1, ()), hwp, .cons (vecHolds_v4f64_of_setWidth ?_)
        (.cons (vecHolds_v4f64_of_setWidth ?_) .nil)⟩, hd2.trans hd1⟩,
        vecFrame_upd (fun r hr => (hg2 r (ne_of_not_mem_x64Scratch hr).1).trans
            (hg1 r (ne_of_not_mem_x64Scratch hr).1))
          (fun vr hvr => by
            simp only [List.cons_append, List.nil_append, x64VecScratch, List.mem_cons,
              List.not_mem_nil, or_false, not_or] at hvr
            rw [hv2' vr hvr.2.1, hv1' vr hvr.1]) (Or.inr (hs2.trans hs1))⟩
      · dsimp only [x64Mach]
        rw [hv2' v0 h01, h0, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512)]
        exact BitVec.setWidth_eq (toBits (Ty.vec 2 f64) va0)
      · dsimp only [x64Mach]
        rw [h1, BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512)]
        exact BitVec.setWidth_eq (toBits (Ty.vec 2 f64) va1)

end LeanQbe.T.Amd64

