module

public import LeanQbe.T.IselStepAttr
public import LeanQbe.T.Amd64.Isel
public import LeanQbe.T.Amd64.IselVec
public import LeanQbe.T.Logic.BvBitTactics

/-!
# SysV x64 `@[scoped isel_step]` Rules, `Reg64s`/`RegZmms` `@[scoped grind =]`, & `isel_x64_frame`

Centralizes x64 backend proof automation over `LeanQbe.T.Amd64.{Base,Isel,IselVec}`:
1. `@[bv_bit_simp]` registration for Kraken x64 `take`, `drop`, and `replaceLow`.
2. `RegZmms` and `regW` read-over-write `@[grind =]` / `@[scoped grind =]` packs.
3. 25+ `@[scoped isel_step]` rules (`mov64`, `movi64`, `movl32`, `movD`, `movlD`, `moviD`, `movW`,
   `movzx8/16`, `movzxW`, `movsx8/16/32`, `xorl_zero`, `add64_reg`, `sub64_reg`, `lea64`, `negW`,
   `notW`, `incW`, `decW`, `setcc`, `vmovdqu32`, `movups`, `vmovIn`, `vmovq`, `pshufd`,
   `vpternlogd`).
4. Generalized `isel_x64_frame` (and `isel_x64_frame_all`) discharging GPR, ZMM, and flag-mask
   framing (`maskAll`, `maskNone`, status equality, `keepsFlags_of_bits`) via `grind`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

attribute [bv_bit_simp] getLsbD_take getLsbD_drop getLsbD_replaceLow

/-! ## 1. Shared x64 `Frame`, `RegZmms`, and `Program.wp` combinators -/

theorem x64_frame_of_eq {s s' : MachineData} {g : List Reg64} {f : FlagMask}
    (hregs : ∀ r, r ∉ g → s'.regs.get64 r = s.regs.get64 r)
    (hzmms : s'.zmms = s.zmms)
    (hflags : x64Mach.UpdFlags x64CondReads s s' f) :
    x64Mach.Frame x64CondReads s s' g [] f :=
  ⟨hregs, fun vr _ => by simp only [hzmms], hflags⟩

theorem updFlags_maskAll (s s' : MachineData) : x64Mach.UpdFlags x64CondReads s s' maskAll := by
  intro cc h
  cases cc <;> exact absurd h (by decide)

theorem updFlags_of_status_eq {s s' : MachineData} (h : s'.status = s.status) (m : FlagMask) :
    x64Mach.UpdFlags x64CondReads s s' m := fun _ _ => by
  simp only [h]

theorem x64_wp_step_dir [Host] {E : Int64 → MachineData → Prop}
    {dir : Directive} {rest : List Directive} {s : MachineData} {P Q : MachineData → Prop}
    (hd : Directive.FallsTo dir s P)
    (hk : ∀ s', P s' → _root_.Program.wp rest Q E s') :
    _root_.Program.wp (dir :: rest) Q E s :=
  Program.wp.cons (Directive.FallsTo.wp hd) hk

theorem x64_wp_step_last [Host] {E : Int64 → MachineData → Prop}
    {dir : Directive} {s : MachineData} {P Q : MachineData → Prop}
    (hd : Directive.FallsTo dir s P)
    (hk : ∀ s', P s' → Q s') :
    _root_.Program.wp [dir] Q E s :=
  Program.wp.mono (Directive.FallsTo.wp hd) hk

@[simp, grind =] theorem RegZmms.get512_set512_same (s : RegZmms) (r : RegMm) (v : BitVec 512) :
    (s.set512 r v).get512 r = v := by
  cases r <;> rfl

@[simp, grind =] theorem RegZmms.get512_set512_of_ne (s : RegZmms) {r r' : RegMm} (h : r ≠ r')
    (v : BitVec 512) : (s.set512 r v).get512 r' = s.get512 r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl h

@[grind =] theorem RegZmms.get512_set512 (s : RegZmms) (r r' : RegMm) (v : BitVec 512) :
    (s.set512 r v).get512 r' = if r = r' then v else s.get512 r' := by
  split
  · subst r'; exact RegZmms.get512_set512_same s r v
  · exact RegZmms.get512_set512_of_ne s ‹_› v

@[grind =] theorem RegZmms.get_eq_setWidth (s : RegZmms) {aw : AvxWidth} (r : AvxReg aw) :
    s.get r = (s.get512 r.base).setWidth aw.bits := by
  simp only [RegZmms.get, take_eq_setWidth]

@[grind =] theorem RegZmms.set_eq (s : RegZmms) {aw : AvxWidth} (r : AvxReg aw) (v : aw.type) :
    s.set r v = s.set512 r.base (v.setWidth 512) := by
  cases r <;> simp [RegZmms.set, AvxReg.base, BitVec.setWidth_eq]

@[simp, grind =] theorem RegZmms.get512_set_same (s : RegZmms) {aw : AvxWidth} (r : AvxReg aw)
    (v : aw.type) :
    (s.set r v).get512 r.base = v.setWidth 512 := by
  rw [RegZmms.set_eq, RegZmms.get512_set512_same]

@[simp, grind =] theorem RegZmms.get512_set_xmm_same (s : RegZmms) (r : RegMm) (v : BitVec 128) :
    (s.set (.xmm r) v).get512 r = v.setWidth 512 :=
  RegZmms.get512_set_same s (.xmm r) v

@[simp, grind =] theorem AvxReg.base_xmm (r : RegMm) : (AvxReg.xmm r).base = r := rfl
@[simp, grind =] theorem AvxReg.base_ymm (r : RegMm) : (AvxReg.ymm r).base = r := rfl
@[simp, grind =] theorem AvxReg.base_zmm (r : RegMm) : (AvxReg.zmm r).base = r := rfl

@[simp] theorem x64AvxRegOf_base (w : SlotWidth) (r : RegMm) :
    (x64AvxRegOf w r).base = r := by
  cases w <;> rfl

@[simp] theorem RegZmms.get512_set_avx_same (s : RegZmms) (w : SlotWidth) (r : RegMm)
    (v : (x64AwOf w).type) :
    (s.set (x64AvxRegOf w r) v).get512 r = v.setWidth 512 := by
  have h := RegZmms.get512_set_same s (x64AvxRegOf w r) v
  cases w <;> exact h

@[grind =] theorem RegZmms.get512_set_of_ne (s : RegZmms)
    {aw : AvxWidth} {r : AvxReg aw} {r' : RegMm}
    (h : r.base ≠ r') (v : aw.type) : (s.set r v).get512 r' = s.get512 r' := by
  rw [RegZmms.set_eq, RegZmms.get512_set512_of_ne _ h]

@[grind =] theorem RegZmms.get512_set_xmm_of_ne (s : RegZmms) {r r' : RegMm} (h : r ≠ r')
    (v : BitVec 128) : (s.set (.xmm r) v).get512 r' = s.get512 r' :=
  RegZmms.get512_set_of_ne s (r := .xmm r) h v

theorem RegZmms.get512_set_avx_of_ne (s : RegZmms) (w : SlotWidth) {r r' : RegMm}
    (h : r ≠ r') (v : (x64AwOf w).type) : (s.set (x64AvxRegOf w r) v).get512 r' = s.get512 r' := by
  apply RegZmms.get512_set_of_ne
  cases w <;> exact h

@[simp, grind =] theorem RegZmms.get512_setLegacy_xmm (s : RegZmms) (r : RegMm) (v : BitVec 128) :
    (s.setLegacy (.xmm r) v).get512 r = (s.get512 r).replaceLow v := by
  simp [RegZmms.setLegacy, RegZmms.get512_set512_same]

@[grind =] theorem RegZmms.get512_setLegacy_of_ne (s : RegZmms)
    {aw : AvxWidth} {r : AvxReg aw} {r' : RegMm}
    (h : r.base ≠ r') (v : aw.type) : (s.setLegacy r v).get512 r' = s.get512 r' := by
  cases r <;> simp only [RegZmms.setLegacy, AvxReg.base] at h ⊢ <;>
    exact RegZmms.get512_set512_of_ne _ h _

@[grind =] theorem RegZmms.get512_setLegacy_xmm_of_ne (s : RegZmms) {r r' : RegMm} (h : r ≠ r')
    (v : BitVec 128) : (s.setLegacy (.xmm r) v).get512 r' = s.get512 r' :=
  RegZmms.get512_setLegacy_of_ne s (r := .xmm r) h v

theorem imm8_take (imm : BitVec 8) : (BitVec.ofNat 64 imm.toNat).take 8 = imm := by
  rw [take_eq_setWidth]; apply BitVec.eq_of_toNat_eq; simp

/-- Result of `movW w rd rs`: full 64-bit register on `.W64`, zero-extended 32-bit on `W8/16/32`. -/
@[expose, simp] def movWVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W64 => x
  | _    => (x.setWidth 32).setWidth 64

@[grind =] theorem setWidth_movWVal (w : Width) (x : BitVec 64) :
    (movWVal w x).setWidth w.bits = x.setWidth w.bits := by
  cases w <;> dsimp only [movWVal, Width.bits] <;>
    first | rfl | rw [BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_setWidth_of_le _ (by decide)]

theorem setWidth_movWVal_of_le {n : Nat} (w : Width) (hn : n ≤ w.bits) (x : BitVec 64) :
    (movWVal w x).setWidth n = x.setWidth n := by
  rw [← BitVec.setWidth_setWidth_of_le _ hn, setWidth_movWVal, BitVec.setWidth_setWidth_of_le _ hn]

/-! ## 2. Scoped `@[isel_step]` Rules & `isel_x64_frame` -/

namespace IselStep

private theorem zeroExtend_truncate_of_fitsUImm32_step {c : BitVec 64}
    (h : fitsUImm32 c = true) : (c.truncate 32).zeroExtend 64 = c := by
  have hsh : c >>> 32 = 0#64 := beq_iff_eq.mp h
  have hbit : ∀ i, 32 ≤ i → c.getLsbD i = false := fun i h32 => by
    have hb := congrArg (fun bv => bv.getLsbD (i - 32)) hsh
    simpa [BitVec.getLsbD_ushiftRight, show 32 + (i - 32) = i by omega] using hb
  bv_bit_grind

@[scoped isel_step]
theorem fallsTo_mov64 (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (ins (.mov (.reg (q rd)) (.reg (q rs)))) s
      (· = { s with regs := s.regs.set64 rd (s.regs.get64 rs) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_movD (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (movD rd rs) s
      (· = { s with regs := s.regs.set64 rd (s.regs.get64 rs) }) :=
  fallsTo_mov64 s rd rs

@[scoped isel_step]
theorem fallsTo_movI (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (.instr (movI rd rs)) s
      (· = { s with regs := s.regs.set64 rd (s.regs.get64 rs) }) :=
  fallsTo_mov64 s rd rs

@[scoped isel_step]
theorem fallsTo_movi64 (s : MachineData) (rd : Reg64) (c0 : BitVec 64) :
    Directive.FallsTo (ins (.mov (.reg (q rd)) (.imm (.int64 (Int64.ofBitVec c0))))) s
      (· = { s with regs := s.regs.set64 rd c0 }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, Int64.toBitVec_ofBitVec, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_x64MoviD (s : MachineData) (rd : Reg64) (c0 : BitVec 64) :
    Directive.FallsTo (x64MoviD rd c0) s
      (· = { s with regs := s.regs.set64 rd c0 }) :=
  fallsTo_movi64 s rd c0

@[scoped isel_step]
theorem fallsTo_moviD (s : MachineData) (rd : Reg64) (c0 : BitVec 64) :
    Directive.FallsTo (moviD rd c0) s
      (· = { s with regs := s.regs.set64 rd c0 }) := by
  intro _ _ _ _ _ hk
  unfold moviD moviI
  split
  · rename_i hfit
    simp only [t_step_simp, ConstExpr.interp!, Int64.toBitVec_ofBitVec,
      zeroExtend_truncate_of_fitsUImm32_step hfit]
    exact hk _ rfl
  · simp only [t_step_simp, ConstExpr.interp!, Int64.toBitVec_ofBitVec,
      BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
    exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_moviI (s : MachineData) (rd : Reg64) (c0 : BitVec 64) :
    Directive.FallsTo (.instr (moviI rd c0)) s
      (· = { s with regs := s.regs.set64 rd c0 }) :=
  fallsTo_moviD s rd c0

@[scoped isel_step]
theorem fallsTo_movl32 (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (ins32 (.mov (.reg (d rd)) (.reg (d rs)))) s
      (· = { s with regs := s.regs.set64 rd (((s.regs.get64 rs).setWidth 32).zeroExtend 64) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_movlD (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (movlD rd rs) s
      (· = { s with regs := s.regs.set64 rd (((s.regs.get64 rs).setWidth 32).zeroExtend 64) }) :=
  fallsTo_movl32 s rd rs

@[scoped isel_step]
theorem fallsTo_movW (w : Width) (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (movW w rd rs) s
      (· = { s with regs := s.regs.set64 rd (movWVal w (s.regs.get64 rs)) }) := by
  intro _ _ _ _ _ hk
  cases w <;> simp only [movW, t_step_simp, BitVec.zeroExtend_eq_setWidth] <;> exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_movWI (w : Width) (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (.instr (movWI w rd rs)) s
      (· = { s with regs := s.regs.set64 rd (movWVal w (s.regs.get64 rs)) }) :=
  fallsTo_movW w s rd rs

@[scoped isel_step]
theorem fallsTo_movzx8 (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (ins32 (.movzx (.reg (d rd)) (.reg (b8 rs)))) s
      (· = { s with regs := s.regs.set64 rd (((s.regs.get64 rs).setWidth 8).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, BitVec.zeroExtend_eq_setWidth]
  rw [show (((s.regs.get64 rs).setWidth 8).setWidth 32).setWidth 64 =
      ((s.regs.get64 rs).setWidth 8).setWidth 64 by bv_bit_grind]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_movzx16 (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (ins32 (.movzx (.reg (d rd)) (.reg (h16 rs)))) s
      (· = { s with regs := s.regs.set64 rd (((s.regs.get64 rs).setWidth 16).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, BitVec.zeroExtend_eq_setWidth]
  rw [show (((s.regs.get64 rs).setWidth 16).setWidth 32).setWidth 64 =
      ((s.regs.get64 rs).setWidth 16).setWidth 64 by bv_bit_grind]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_movzxW (w : Width) (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (movzxW w rd rs) s
      (· = { s with
        regs := s.regs.set64 rd (((s.regs.get64 rs).setWidth w.bits).setWidth 64) }) := by
  cases w with
  | W8 => exact fallsTo_movzx8 s rd rs
  | W16 => exact fallsTo_movzx16 s rd rs
  | W32 => exact fallsTo_movl32 s rd rs
  | W64 =>
    intro _ _ _ _ _ hk
    simp only [movzxW, movzxWI, t_step_simp]
    exact hk _ (by simp [Width.bits])

@[scoped isel_step]
theorem fallsTo_movsx8 (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (insW w (.movsx (.reg (regW w rd)) (.reg (b8 rs)))) s
      (· = { s with regs :=
        s.regs.set64 rd ((((s.regs.get64 rs).setWidth 8).signExtend w.bits).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl <;>
    simp only [insW, regW, t_step_simp, Reg64s.set, BitVec.zeroExtend_eq_setWidth, Width.bits] <;>
    exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_movsx16 (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (insW w (.movsx (.reg (regW w rd)) (.reg (h16 rs)))) s
      (· = { s with regs :=
        s.regs.set64 rd ((((s.regs.get64 rs).setWidth 16).signExtend w.bits).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl <;>
    simp only [insW, regW, t_step_simp, Reg64s.set, BitVec.zeroExtend_eq_setWidth, Width.bits] <;>
    exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_movsx32 (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (ins (.movsx (.reg (q rd)) (.reg (d rs)))) s
      (· = { s with regs := s.regs.set64 rd (((s.regs.get64 rs).setWidth 32).signExtend 64) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_xorl_zero (s : MachineData) (r : Reg64) :
    Directive.FallsTo (ins32 (.xor (.reg (d r)) (.reg (d r)))) s
      (fun s' => ∃ status, s' = { s with regs := s.regs.set64 r 0#64, status }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, Kraken.Effects.All, BitVec.xor_self, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_zero]
  intro _; exact hk _ ⟨_, rfl⟩

@[scoped isel_step]
theorem fallsTo_add64_reg (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (ins (.add (.reg (q rd)) (.reg (q rs)))) s
      (fun s' => ∃ status,
        s' = { s with regs := s.regs.set64 rd (s.regs.get64 rd + s.regs.get64 rs), status }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; rw [BitVec.add_comm]; exact hk _ ⟨_, rfl⟩

@[scoped isel_step]
theorem fallsTo_sub64_reg (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (ins (.sub (.reg (q rd)) (.reg (q rs)))) s
      (fun s' => ∃ status,
        s' = { s with regs := s.regs.set64 rd (s.regs.get64 rd - s.regs.get64 rs), status }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; exact hk _ ⟨_, rfl⟩

@[scoped isel_step]
theorem fallsTo_lea64 (s : MachineData) (rd : Reg64) (addr : AddrExpr) (a : BitVec 64)
    (ha : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a) :
    Directive.FallsTo (ins (.lea (q rd) addr)) s
      (· = { s with regs := s.regs.set64 rd a }) := by
  intro _ p _ _ _ hk; simp only [t_step_simp, ha p]; exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_setcc (s : MachineData) (cc : CondCode) (rd : Reg64) :
    Directive.FallsTo (ins8 (.setcc cc (.reg (b8 rd)))) s
      (· = { s with regs := (s.regs.set64 rd
        ((s.regs.get64 rd).replaceLow (BitVec.ofNat 8 (cc.interp s.status).toNat))) }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp, Reg64s.set]
  cases h : cc.interp s.status <;> exact hk _ (by simp [Width.bits, h])

@[scoped isel_step]
theorem fallsTo_notW_z (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.not (.reg (regW w rd)))) s (fun s' =>
      ∃ rv, rv.setWidth w.bits = ~~~((s.regs.get64 rd).setWidth w.bits) ∧
        (w = .W32 → rv = (~~~((s.regs.get64 rd).setWidth w.bits)).setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hk
  cases w <;> simp only [insW, regW, t_step_simp, Reg64s.set]
  · exact hk _ ⟨_, setWidth_replaceLow (by decide) _ _, (fun h => by cases h), rfl⟩
  · exact hk _ ⟨_, setWidth_replaceLow (by decide) _ _, (fun h => by cases h), rfl⟩
  · exact hk _ ⟨_, by simp [Width.bits], (fun _ => by simp), rfl⟩
  · exact hk _ ⟨_, rfl, (fun h => by cases h), rfl⟩

theorem fallsTo_notW (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.not (.reg (regW w rd)))) s (fun s' =>
      ∃ rv, rv.setWidth w.bits = ~~~((s.regs.get64 rd).setWidth w.bits) ∧
        s' = { s with regs := s.regs.set64 rd rv }) :=
  fun {_} _ _ _ _ hk =>
    fallsTo_notW_z w s rd _ _ _ _ fun s' ⟨rv, h1, _, h2⟩ => hk s' ⟨rv, h1, h2⟩

@[scoped isel_step]
theorem fallsTo_negW_z (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.neg (.reg (regW w rd)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = -((s.regs.get64 rd).setWidth w.bits) ∧
        (w = .W32 → rv = (-((s.regs.get64 rd).setWidth w.bits)).setWidth 64) ∧
        st.zf = decide (-((s.regs.get64 rd).setWidth w.bits) = 0#w.bits) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  cases w <;> simp only [insW, regW, t_step_simp, Reg64s.set, StatusFlags.from_result] <;>
    refine hk _ ⟨_, _, ?_, ?_, rfl, rfl⟩
  · exact setWidth_replaceLow (by decide) _ _
  · exact fun h => by cases h
  · exact setWidth_replaceLow (by decide) _ _
  · exact fun h => by cases h
  · simp [Width.bits]
  · exact fun _ => by simp [Width.bits]
  · rfl
  · exact fun h => by cases h

theorem fallsTo_negW (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.neg (.reg (regW w rd)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = -((s.regs.get64 rd).setWidth w.bits) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) :=
  fun {_} _ _ _ _ hk =>
    fallsTo_negW_z w s rd _ _ _ _ fun s' ⟨rv, st, h1, _, _, h2⟩ => hk s' ⟨rv, st, h1, h2⟩

@[scoped isel_step]
theorem fallsTo_incW_z (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.inc (.reg (regW w rd)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = (s.regs.get64 rd).setWidth w.bits + 1#w.bits ∧
        (w = .W32 → rv = ((s.regs.get64 rd).setWidth w.bits + 1#w.bits).setWidth 64) ∧
        st.zf = decide ((s.regs.get64 rd).setWidth w.bits + 1#w.bits = 0#w.bits) ∧
        st.cf = s.status.cf ∧ s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  cases w <;> simp only [insW, regW, t_step_simp, Reg64s.set, StatusFlags.from_result] <;>
    refine hk _ ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩
  all_goals first
    | (rw [setWidth_replaceLow (by decide)]; rfl)
    | (intro h; cases h; simp [Width.bits]; done)
    | (simp [Width.bits]; done)
    | rfl

theorem fallsTo_incW (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.inc (.reg (regW w rd)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = (s.regs.get64 rd).setWidth w.bits + 1#w.bits ∧
        st.cf = s.status.cf ∧ s' = { s with regs := s.regs.set64 rd rv, status := st }) :=
  fun {_} _ _ _ _ hk =>
    fallsTo_incW_z w s rd _ _ _ _ fun s' ⟨rv, st, h1, _, _, hcf, h2⟩ =>
      hk s' ⟨rv, st, h1, hcf, h2⟩

@[scoped isel_step]
theorem fallsTo_decW_z (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.dec (.reg (regW w rd)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = (s.regs.get64 rd).setWidth w.bits - 1#w.bits ∧
        (w = .W32 → rv = ((s.regs.get64 rd).setWidth w.bits - 1#w.bits).setWidth 64) ∧
        st.zf = decide ((s.regs.get64 rd).setWidth w.bits - 1#w.bits = 0#w.bits) ∧
        st.cf = s.status.cf ∧ s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  cases w <;> simp only [insW, regW, t_step_simp, Reg64s.set, StatusFlags.from_result] <;>
    refine hk _ ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩
  all_goals first
    | (rw [setWidth_replaceLow (by decide)]; rfl)
    | (intro h; cases h; simp [Width.bits]; done)
    | (simp [Width.bits]; done)
    | rfl

theorem fallsTo_decW (w : Width) (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.dec (.reg (regW w rd)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = (s.regs.get64 rd).setWidth w.bits - 1#w.bits ∧
        st.cf = s.status.cf ∧ s' = { s with regs := s.regs.set64 rd rv, status := st }) :=
  fun {_} _ _ _ _ hk =>
    fallsTo_decW_z w s rd _ _ _ _ fun s' ⟨rv, st, h1, _, _, hcf, h2⟩ =>
      hk s' ⟨rv, st, h1, hcf, h2⟩

@[scoped isel_step]
theorem fallsTo_vmovdqu32_reg (w : SlotWidth) (vd vs : RegMm) (s : MachineData) :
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
theorem fallsTo_movups_reg (vd vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.movups (.avx (.xmm vd)) (.avx (.xmm vs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.setLegacy (.xmm vd)
        ((s.zmms.get512 vs).setWidth 128)) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, AvxRegOrMem.interp, MachineData.setAvxLegacy,
    MachineData.setAvxLegacyReg, RegZmms.get_eq_setWidth, AvxReg.base]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_vmovIn64_reg (vd : RegMm) (rs : Reg64) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovIn .W64 (.xmm vd) (.reg (q rs)))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        ((s.regs.get64 rs).setWidth 128)) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, MachineData.setAvxReg, BitVec.zeroExtend_eq_setWidth]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_vmovq_reg (vd vs : RegMm) (s : MachineData) :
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
theorem fallsTo_pshufd_reg (vd vs : RegMm) (c : Int64) (s : MachineData) :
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
theorem fallsTo_vpternlogd_128 (vd s2 s3 : RegMm) (c : Int64) (s : MachineData) :
    Directive.FallsTo
      (x64Avx128 (.vpternlogd (.avx (.xmm vd)) (.avx (.xmm s2)) (.avx (.xmm s3)) (.int64 c))) s
      (fun s' => s' = { s with zmms := (s.zmms.set (.xmm vd)
        (BitVec.ternaryLogic
          ((s.zmms.get512 vd).setWidth 128)
          ((s.zmms.get512 s2).setWidth 128)
          ((s.zmms.get512 s3).setWidth 128) (c.toBitVec.setWidth 8))) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, AvxRegOrMem.interp, MachineData.setAvx,
    MachineData.setAvxReg, RegZmms.get_eq_setWidth, AvxReg.base, ConstExpr.interp!,
    take_eq_setWidth]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_vpternlogd_reg (w : SlotWidth) (vd s2 s3 : RegMm) (c : Int64) (s : MachineData) :
    Directive.FallsTo
      (x64Avx w (.vpternlogd (.avx (x64AvxRegOf w vd)) (.avx (x64AvxRegOf w s2))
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

theorem x64_step_mov_cons [Host] {E : Int64 → MachineData → Prop}
    {rd rs : Reg64} {rest : List Directive} {s : MachineData} {Q : MachineData → Prop}
    (hk : _root_.Program.wp rest Q E { s with regs := s.regs.set64 rd (s.regs.get64 rs) }) :
    _root_.Program.wp (ins (.mov (.reg (q rd)) (.reg (q rs))) :: rest) Q E s :=
  x64_wp_step_dir (fallsTo_mov64 s rd rs) (fun _ h => h ▸ hk)

theorem x64_step_mov_last [Host] {E : Int64 → MachineData → Prop}
    {rd rs : Reg64} {s : MachineData} {Q : MachineData → Prop}
    (hk : Q { s with regs := s.regs.set64 rd (s.regs.get64 rs) }) :
    _root_.Program.wp [ins (.mov (.reg (q rd)) (.reg (q rs)))] Q E s :=
  x64_wp_step_last (fallsTo_mov64 s rd rs) (fun _ h => h ▸ hk)

theorem get64_ne_of_not_mem (r : Reg64) (g : List Reg64)
    (h : r ∉ g) (x : Reg64) (hx : x ∈ g) : x ≠ r :=
  fun e => h (e ▸ hx)

@[scoped isel_step]
theorem fallsTo_vmovOut64_reg (rd : Reg64) (vs : RegMm) (s : MachineData) :
    Directive.FallsTo (x64Avx128 (.vmovOut .W64 (.reg (q rd)) (.xmm vs))) s
      (fun s' => s' = { s with regs := s.regs.set64 rd ((s.zmms.get512 vs).setWidth 64) }) := by
  intro _ _ _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, AvxOperation.interp]
  simp only [t_step_simp, RegZmms.get_eq_setWidth, AvxReg.base,
    take_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_x64TernlogD (w : SlotWidth) (vd s2 s3 : RegMm) (imm : BitVec 8)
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

@[scoped isel_step]
theorem fallsTo_or64_reg (rd rs : Reg64) (s : MachineData) :
    Directive.FallsTo (ins (.or (.reg (q rd)) (.reg (q rs)))) s
      (fun s' => ∃ st,
        s' = { s with regs := s.regs.set64 rd (s.regs.get64 rd ||| s.regs.get64 rs),
                      status := st }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp, Kraken.Effects.All]; intro _; exact hk _ ⟨_, rfl⟩

/-- Generalized x64 `Frame` discharger handling arbitrary `gClob`, `vClob`, and flag clobber masks
(`maskAll`, `maskNone` / status equality, or `keepsFlags_of_bits`). -/
macro "isel_x64_frame" : tactic =>
  `(tactic| (
    refine ⟨fun r hr => ?_, fun vr hvr => ?_, ?_⟩
    · simp only [LeanQbe.T.Amd64.x64Scratch, LeanQbe.T.tupDstGprs, LeanQbe.T.tupFlatMap,
        LeanQbe.T.PDst.gprs, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, not_or] at hr
      try dsimp only [LeanQbe.T.Amd64.x64Mach]
      first | done | rfl | grind | (cases r <;> first | rfl | (simp at hr; done))
    · simp only [LeanQbe.T.Amd64.x64VecScratch, LeanQbe.T.tupDstVecs, LeanQbe.T.tupFlatMap,
        LeanQbe.T.PDst.vecs, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, not_or] at hvr
      try dsimp only [LeanQbe.T.Amd64.x64Mach]
      repeat' first
        | done
        | rfl
        | (rw [LeanQbe.T.Amd64.RegZmms.get512_set_xmm_of_ne _ (by rintro rfl; simp at hvr)])
        | (rw [LeanQbe.T.Amd64.RegZmms.get512_setLegacy_xmm_of_ne _ (by rintro rfl; simp at hvr)])
        | (rw [LeanQbe.T.Amd64.RegZmms.get512_set_avx_of_ne _ _ (by rintro rfl; simp at hvr)])
        | (rw [LeanQbe.T.Amd64.RegZmms.get512_set512_of_ne _ (by rintro rfl; simp at hvr)])
        | grind
    · first
      | exact LeanQbe.T.Amd64.updFlags_maskAll _ _
      | exact LeanQbe.T.Amd64.updFlags_of_status_eq rfl _
      | (apply LeanQbe.T.Amd64.updFlags_of_status_eq; assumption)
      | assumption
      | (apply LeanQbe.T.Amd64.keepsFlags_of_bits <;> intro _ <;>
           first | rfl | assumption | grind)))

/-- Discharge `x64Mach.Frame x64CondReads s s' gClob [] maskAll` goals from `isel_steps`. -/
macro "isel_x64_frame_all" : tactic =>
  `(tactic| isel_x64_frame)

end IselStep

export IselStep (
  fallsTo_movD fallsTo_movlD fallsTo_moviD fallsTo_movW
  fallsTo_movzx8 fallsTo_movzx16 fallsTo_movzxW
  fallsTo_movsx8 fallsTo_movsx16 fallsTo_movsx32
  fallsTo_setcc
  fallsTo_notW_z fallsTo_notW
  fallsTo_negW_z fallsTo_negW
  fallsTo_incW_z fallsTo_incW
  fallsTo_decW_z fallsTo_decW
)

end LeanQbe.T.Amd64
