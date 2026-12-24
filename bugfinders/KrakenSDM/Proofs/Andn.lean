module

public import KrakenSDM.Proofs.Bmi2
public import KrakenSDM.Proofs.BitCount
import all Kraken.Mem

open Kraken.X64

/-!
# `andn`, `pdep`, `pext`

Soundness and completeness of Kraken's BMI1 `andn d, v, src` (`VEX.LZ.0F38.W0/W1 F2 /r`) and BMI2
`pdep d, v, src` (`VEX.LZ.F2.0F38.W0/W1 F5 /r`) and `pext` (`F3`), at 32 and 64 bits, from every
register and every memory operand in scope, at either address size, with any three registers (equal
ones included). `d` is in `ModRM.reg`, `v` in `VEX.vvvv` and `src` in `ModRM.r/m`.

- `andn` writes `~v & src`, sets SF and ZF from it, clears CF and OF, and leaves AF and PF undefined
  on both sides; Kraken chooses a whole `StatusFlags` and keeps the defined ones, so the undefined
  values range over `StatusFlags` on both sides (`bmivPicks`, as `Proofs/BitCount.lean`).
- `pdep` and `pext` touch no flag. The spec's loops (`for i := 0 to operand_size - 1`, with a
  running `j`) and Kraken's `Fin.foldl` with a `(result, j)` accumulator agree by one loop lemma
  (`specStep_foldl`): the spec sets bit `dst i j` with `result[dst] := src[s]`, Kraken ORs it in,
  and the two agree because no bit at or above the next destination is set yet.
- The forms raise #UD without `CPUID.BMI1` (`andn`) or `CPUID.BMI2` (`pdep`, `pext`), which `Inv`
  provides under the instruction's feature (`BmiV.feat`), and check none of the AVX state.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The loops of `pdep` and `pext` -/

/-- One step of Kraken's `pdep`/`pext` loop at bit `i`, with `s.2` mask bits seen so far: when mask
bit `i` is set, bit `src i j` of `x` is ORed in at bit `dst i j`. -/
def bitStep {n : Nat} (x m : BitVec n) (src dst : Nat → Nat → Nat) (s : BitVec n × Nat) (i : Nat) :
    BitVec n × Nat :=
  if m.getLsbD i then (s.1 ||| (BitVec.ofBool (x.getLsbD (src i s.2))).zeroExtend n <<< dst i s.2, s.2 + 1)
  else (s.1, s.2)

/-- One step of the spec's `pdep`/`pext` loop at bit `i`: `result[D] := x[S]` when mask bit `i` is
set. -/
def specStep {n : Nat} (x m : BitVec n) (S D : Int → Int → Int) (i : Int) (s : Bits × Int) : Bits × Int :=
  if IsaEq.eq (Sliceable.slice (⟨n, m⟩ : Bits) i 1) (Isa.bv 1 1) = true then
    (Isa.setSlice s.1 (D i s.2) 1 (Sliceable.slice (⟨n, x⟩ : Bits) (S i s.2) 1), s.2 + 1)
  else (s.1, s.2)

/-- Kraken's `pdep` of `x` under mask `m`. -/
def pdepBV {n : Nat} (x m : BitVec n) : BitVec n :=
  (Fin.foldl n (fun s i => bitStep x m (fun _ j => j) (fun i _ => i) s i.val) (0#n, 0)).1

/-- Kraken's `pext` of `x` under mask `m`. -/
def pextBV {n : Nat} (x m : BitVec n) : BitVec n :=
  (Fin.foldl n (fun s i => bitStep x m (fun i _ => i) (fun _ j => j) s i.val) (0#n, 0)).1

theorem slice_bit_eq {n : Nat} (m : BitVec n) (i : Nat) :
    IsaEq.eq (Sliceable.slice (⟨n, m⟩ : Bits) (i : Int) 1) (Isa.bv 1 1) = m.getLsbD i := by
  simp only [Sliceable.slice_mk, IsaEq.eq_bits, Isa.bv, Int.toNat_one, Int.toNat_natCast]
  simp only [Bits.mk_inj]
  cases h : m.getLsbD i
  · simp only [decide_eq_false_iff_not]; intro he
    have := congrArg (·.getLsbD 0) he; simp [h] at this
  · simp only [decide_eq_true_eq]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have : j = 0 := by omega
    subst this; simp [h]

/-- The spec's one-bit assignment `r[d] := x[s]` is Kraken's OR when bit `d` of `r` is clear. -/
theorem setSlice_bit_or {n : Nat} (r x : BitVec n) (d s : Nat) (hr : r.getLsbD d = false) :
    Isa.setSlice ⟨n, r⟩ (d : Int) 1 (Sliceable.slice (⟨n, x⟩ : Bits) (s : Int) 1) =
      ⟨n, r ||| (BitVec.ofBool (x.getLsbD s)).zeroExtend n <<< d⟩ := by
  simp only [Isa.setSlice, Sliceable.slice_mk, checked_eq, Int.toNat_one, Int.toNat_natCast, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases hkd : k = d
  · subst hkd; rw [BitVec.getLsbD_eq_getElem hk] at hr; simp [hr, hk]
  · have h0 : (k - d = 0) ↔ k < d := by omega
    simp [hk, h0]
    rcases Nat.lt_or_gt_of_ne hkd with h | h <;> simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-- The loop lemma: from bit `a` on, `k` steps of the spec's loop and of Kraken's agree, as long as
the destinations grow with `i` (and strictly when a bit is written) and no bit at or above the
current destination is set yet. -/
theorem specStep_foldl {n : Nat} (x m : BitVec n) (src dst : Nat → Nat → Nat) (S D : Int → Int → Int)
    (hS : ∀ i j : Nat, S i j = src i j) (hD : ∀ i j : Nat, D i j = dst i j)
    (h1 : ∀ i j, dst i j ≤ dst (i + 1) j) (h2 : ∀ i j, dst i j < dst (i + 1) (j + 1)) :
    ∀ (k a : Nat) (r : BitVec n) (j : Nat), (∀ l, dst a j ≤ l → r.getLsbD l = false) →
      (List.range' a k).foldl (fun s (i : Nat) => specStep x m S D ((0 : Int) + (i : Int)) s) (⟨n, r⟩, (j : Int)) =
        let t := (List.range' a k).foldl (bitStep x m src dst) (r, j); (⟨n, t.1⟩, (t.2 : Int)) := by
  intro k
  induction k with
  | zero => intro a r j _; rfl
  | succ k ih =>
    intro a r j hr
    simp only [List.range', List.foldl_cons]
    have hi : ((0 : Int) + (a : Int)) = (a : Int) := by omega
    by_cases hm : m.getLsbD a = true
    · have e1 : specStep x m S D ((0 : Int) + (a : Int)) (⟨n, r⟩, (j : Int)) =
          (⟨n, r ||| (BitVec.ofBool (x.getLsbD (src a j))).zeroExtend n <<< dst a j⟩, ((j + 1 : Nat) : Int)) := by
        simp only [specStep, hi, slice_bit_eq, hm, ite_true, hS, hD]
        rw [setSlice_bit_or r x _ _ (hr _ (Nat.le_refl _))]
        simp
      have e2 : bitStep x m src dst (r, j) a =
          (r ||| (BitVec.ofBool (x.getLsbD (src a j))).zeroExtend n <<< dst a j, j + 1) := by
        simp [bitStep, hm]
      rw [e1, e2]
      apply ih
      intro l hl
      have := h2 a j
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hr l (by omega)]
      simp; intro _ _ _; omega
    · have hm' : m.getLsbD a = false := by simpa using hm
      have e1 : specStep x m S D ((0 : Int) + (a : Int)) (⟨n, r⟩, (j : Int)) = (⟨n, r⟩, (j : Int)) := by
        simp only [specStep, hi, slice_bit_eq, hm', Bool.false_eq_true, ite_false]
      have e2 : bitStep x m src dst (r, j) a = (r, j) := by simp [bitStep, hm']
      rw [e1, e2]
      exact ih _ r j fun l hl => hr l (Nat.le_trans (h1 a j) hl)

theorem forIn_ite_yield {α β : Type} (l : List α) (init : β) (c : α → β → Bool) (f g : α → β → β) :
    (forIn (m := Id) l init fun a b => if c a b = true then pure (ForInStep.yield (f a b))
      else pure (ForInStep.yield (g a b))) = pure (l.foldl (fun b a => if c a b then f a b else g a b) init) := by
  rw [← List.forIn_pure_yield_eq_foldl]
  congr; funext a b; split <;> rfl

theorem finFoldl_eq_range' {α : Type} (n : Nat) (f : α → Nat → α) (init : α) :
    Fin.foldl n (fun s i => f s i.val) init = (List.range' 0 n).foldl f init := by
  have h : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [Fin.foldl_eq_finRange_foldl, ← List.range_eq_range', ← h, List.foldl_map]

/-- The spec's `pdep` is Kraken's. -/
theorem Instr_PDEP_eq (n : Nat) (x m : BitVec n) : Instr_PDEP n ⟨n, x⟩ ⟨n, m⟩ = ⟨n, pdepBV x m⟩ := by
  simp only [Instr_PDEP, Id.run, forIn_ite_yield, intRange_nat, List.foldl_map, List.range_eq_range']
  have h := specStep_foldl x m (fun _ j => j) (fun i _ => i) (fun _ j => j) (fun i _ => i) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => Nat.le_succ _) (fun _ _ => Nat.lt_succ_self _) n 0 0 0 (fun _ _ => by simp)
  have h2 : pdepBV x m = ((List.range' 0 n).foldl (bitStep x m (fun _ j => j) (fun i _ => i)) (0#n, 0)).1 :=
    finFoldl_eq_range' n (bitStep x m (fun _ j => j) (fun i _ => i)) (0#n, 0) ▸ rfl
  rw [h2]
  exact congrArg Prod.fst h

/-- The spec's `pext` is Kraken's. -/
theorem Instr_PEXT_eq (n : Nat) (x m : BitVec n) : Instr_PEXT n ⟨n, x⟩ ⟨n, m⟩ = ⟨n, pextBV x m⟩ := by
  simp only [Instr_PEXT, Id.run, forIn_ite_yield, intRange_nat, List.foldl_map, List.range_eq_range']
  have h := specStep_foldl x m (fun i _ => i) (fun _ j => j) (fun i _ => i) (fun _ j => j) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.lt_succ_self _) n 0 0 0 (fun _ _ => by simp)
  have h2 : pextBV x m = ((List.range' 0 n).foldl (bitStep x m (fun i _ => i) (fun _ j => j)) (0#n, 0)).1 :=
    finFoldl_eq_range' n (bitStep x m (fun i _ => i) (fun _ j => j)) (0#n, 0) ▸ rfl
  rw [h2]
  exact congrArg Prod.fst h

/-- The spec's `andn`: `~x & y`, OF and CF cleared, SF and ZF from the result, AF and PF unspecified. -/
theorem Instr_ANDN_run (n : Nat) (x y : BitVec n) (σ : St) :
    (Instr_ANDN n ⟨n, x⟩ ⟨n, y⟩).run σ =
      .choose 1 fun af => .choose 1 fun p =>
        .ok (⟨n, ~~~x &&& y⟩, { σ with
          rflags := setStatus σ.rflags false (p.getLsbD 0) (af.getLsbD 0) ((~~~x &&& y) == 0) (~~~x &&& y).msb
            false }) := by
  simp [-Isa.setSlice_mk, Instr_ANDN, Logic.and, Logic.not, Bits.and, Bits.same, Isa.Is_Zero,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, Isa.bv, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  simp [setStatus]
  funext a; congr 1

/-! ## The three operations -/

/-- `andn`, `pdep` and `pext`: a destination in `ModRM.reg`, a register in `VEX.vvvv` and a register
or memory operand in `ModRM.r/m`. -/
inductive BmiV
  | andn
  | pdep
  | pext
  deriving DecidableEq

/-- The encoder's forms for each. -/
def BmiV.ops : BmiV → Bmi3
  | .andn => .andn
  | .pdep => .pdep
  | .pext => .pext

/-- Kraken's constructor for each. -/
def BmiV.op : BmiV → {w : Width} → Reg w → Reg w → RegOrMem w → Operation w
  | .andn, _, d, v, s => .andn d v s
  | .pdep, _, d, v, s => .pdep d v s
  | .pext, _, d, v, s => .pext d v s

/-- The `pp` field of each one's VEX prefix: none, `F2`, `F3`. -/
def BmiV.pp : BmiV → Nat
  | .andn => 0
  | .pdep => 3
  | .pext => 2

/-- The value each writes, from the `VEX.vvvv` register's value `x` and the `ModRM.r/m` operand's `y`. -/
def BmiV.bv : BmiV → {n : Nat} → BitVec n → BitVec n → BitVec n
  | .andn, _, x, y => ~~~x &&& y
  | .pdep, _, x, y => pdepBV x y
  | .pext, _, x, y => pextBV x y

/-- The processor feature each one's forms check: `CPUID.BMI1` for `andn`, `CPUID.BMI2` otherwise. -/
def BmiV.feat : BmiV → St → Prop
  | .andn, σ => σ.cpuidBmi1 = true
  | .pdep, σ => σ.cpuidBmi2 = true
  | .pext, σ => σ.cpuidBmi2 = true

/-- The status flags after `andn` of result `v`, given the chosen values `f` of the undefined ones. -/
def andnFl {n : Nat} (f : StatusFlags) (v : BitVec n) : StatusFlags :=
  { f with cf := false, zf := v == 0, sf := v.msb, of := false }

/-- Kraken's state after `op` into `d` from the `VEX.vvvv` value `x` and the `ModRM.r/m` value `y`. -/
def bmivK (op : BmiV) (w : Width) (d : Reg64) (x y : BitVec w.bits) (s : MachineData) (pc : Int64)
    (f : StatusFlags) : MachineState :=
  match op with
  | .andn => ⟨{ s.setReg (.low d w) (~~~x &&& y) with status := andnFl f (~~~x &&& y) }, pc⟩
  | .pdep => ⟨s.setReg (.low d w) (pdepBV x y), pc⟩
  | .pext => ⟨s.setReg (.low d w) (pextBV x y), pc⟩

/-- The spec's state after `op` into `d`, ending at `nip`. -/
def bmivS (op : BmiV) (w : Width) (d : Reg64) (x y : BitVec w.bits) (σ : St) (nip : BitVec 64)
    (f : StatusFlags) : St :=
  match op with
  | .andn => { regPost w d (~~~x &&& y) σ nip with rflags := setFlags σ.rflags (andnFl f (~~~x &&& y)) }
  | .pdep => regPost w d (pdepBV x y) σ nip
  | .pext => regPost w d (pextBV x y) σ nip

theorem all_flags (P : Prop) : (∀ _ : StatusFlags, P) ↔ P :=
  ⟨fun h => h ⟨false, false, false, false, false, false⟩, fun h _ => h⟩

theorem interp_bmiv_rr [Labels] (op : BmiV) (w : Width) (d v s : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (op.op (.low d w) (.low v w) (.reg (.low s w)))) st p).All post ↔
      ∀ f, post (bmivK op w d (st.regs.get (.low v w)) (st.regs.get (.low s w)) st p.upper f) := by
  cases op
  · cases w <;>
      simp only [BmiV.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All] <;> rfl
  all_goals
    simp only [bmivK, all_flags]
    cases w <;>
      simp only [BmiV.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All] <;> rfl

theorem interp_bmiv_rm [Labels] (op : BmiV) (a w : Width) (d v : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular a w (op.op (.low d w) (.low v w) (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      ∀ f, post (bmivK op w d (st.regs.get (.low v w)) (BitVec.ofInt w.bits i) st p.upper f) := by
  cases op <;>
  · simp only [BmiV.op, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq,
      Kraken.Effects.All]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA a st.regs.get64 p.upper.toBitVec m dp) w.bytes with
    | none => simp [Kraken.Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      (try simp only [bmivK, all_flags])
      cases w <;> rfl

theorem bmiv_rel (op : BmiV) (w : Width) (hw : Wide w) (d : Reg64) (x y : BitVec w.bits) (s : MachineData)
    (σ : St) (pc pc' : Int64) (f : StatusFlags) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (bmivS op w d x y σ pc.toBitVec f) ∧ (bmivS op w d x y σ pc.toBitVec f).fixed = σ.fixed ∧
      Rel (bmivK op w d x y s pc f) (bmivS op w d x y σ pc.toBitVec f) := by
  cases op
  · have hac : (setFlags σ.rflags (andnFl f (~~~x &&& y))).getLsbD 18 = σ.rflags.getLsbD 18 := by
      simp only [setFlags, setStatus_ac]
    have hfl : flagsOf (setFlags σ.rflags (andnFl f (~~~x &&& y))) = andnFl f (~~~x &&& y) := by
      simp only [setFlags, flagsOf_setStatus]
    have hdf : (setFlags σ.rflags (andnFl f (~~~x &&& y))).getLsbD 10 = σ.rflags.getLsbD 10 := by
      simp only [setFlags, setStatus_df]
    have h2 := regPost_rel w hw d (~~~x &&& y) s σ pc pc' hinv hrel
    exact ⟨h2.1.congr rfl hac, rfl, { h2.2 with flags := hfl, df := hdf.trans hrel.df }⟩
  · have h2 := regPost_rel w hw d (pdepBV x y) s σ pc pc' hinv hrel
    exact ⟨h2.1, rfl, h2.2⟩
  · have h2 := regPost_rel w hw d (pextBV x y) s σ pc pc' hinv hrel
    exact ⟨h2.1, rfl, h2.2⟩

/-! ## The spec's forms -/

/-- The opcode check of each one's forms: `VEX.L` clear, and for `andn` also no `VEX.pp`. -/
def BmiV.bad : BmiV → Instruction_Context → Bool
  | .andn, c => Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x0)) (IsaEq.eq c.vex_LL (Isa.bv 2 0x0)))
  | .pdep, c => Logic.not (IsaEq.eq c.vex_LL (Isa.bv 2 0x0))
  | .pext, c => Logic.not (IsaEq.eq c.vex_LL (Isa.bv 2 0x0))

/-- The CPUID exception condition of each one's forms. -/
def BmiV.cpuid : BmiV → Instruction_Context → M Bool
  | .andn => «cond_CPUID(BMI1)»
  | .pdep => «cond_CPUID(BMI2)»
  | .pext => «cond_CPUID(BMI2)»

/-- What each one's forms do once the sources are read and `Next_IP` is written. -/
def BmiV.write : BmiV → Width → Bits → Bits → Bits → M Unit
  | .andn, w, r, a, b => do
    let result := (← Instr_ANDN (w.bits : Int) a b)
    Write_GPR r result
  | .pdep, w, r, a, b => Write_GPR r (Instr_PDEP (w.bits : Int) a b)
  | .pext, w, r, a, b => Write_GPR r (Instr_PEXT (w.bits : Int) a b)

theorem BmiV.bad_false (op : BmiV) (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 op.pp)
    (hLL : c.vex_LL = Isa.bv 2 0) : op.bad c = false := by
  cases op <;> simp only [BmiV.bad] <;> rw [hLL] <;> (try rw [hpp]) <;> decide

/-- The checks of the forms, for a decode with `VEX.L` clear, `VEX.W` set at 64 bits and clear at 32,
on a processor with the feature. -/
theorem bmiv_conds (op : BmiV) (w : Width) (hw : w = .W32 ∨ w = .W64) (σ : St) (h : Inv σ) (hf : op.feat σ)
    (c : Instruction_Context) (hLL : c.vex_LL = Isa.bv 2 0) (hW : c.rex_w = Isa.bv 1 (w == .W64).toNat) :
    (cond_ModeRealOrVirtual c).run σ = .ok (false, σ) ∧ (op.cpuid c).run σ = .ok (false, σ) ∧
      (cond_VEX_L_1 c).run σ = .ok (false, σ) ∧ (bmi2WCheck w c).run σ = .ok (false, σ) := by
  refine ⟨cond_ModeRealOrVirtual_run σ h c, ?_, by simp only [cond_VEX_L_1]; rw [hLL]; rfl, ?_⟩
  · cases op <;> simp only [BmiV.feat] at hf <;>
      simp [BmiV.cpuid, «cond_CPUID(BMI1)», CPUID_BMI1, «cond_CPUID(BMI2)», CPUID_BMI2, hf]
  · rcases hw with rfl | rfl
    · simp only [bmi2WCheck, cond_VEX_W_1]; rw [hW]; rfl
    · simp only [bmi2WCheck, cond_VEX_W_0]; rw [hW]; rfl

/-- The body of the register forms of `op` at width `w`. -/
def bmivRR (op : BmiV) (w : Width) (d : Decode) : M Unit := do
  let src1 := (← Read_GPR (d.context.evex_v4 ++ d.context.vvvv) (w.bits : Int))
  let src2 := (← Read_GPR ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (w.bits : Int))
  if op.bad d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← op.cpuid d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  Next_IP_write d.ip
  op.write w ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) src1 src2

theorem bmivForm_rr (op : BmiV) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (bmi3Form op.ops (w == .W64) false) d = bmivRR op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- What `op` does once its sources are read: the spec's form from `Next_IP` on, and the step's end. -/
def bmivTail (op : BmiV) (w : Width) (d : Reg64) (nip : BitVec 64) (src1 src2 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  op.write w (idx d) src1 src2
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- `andn`'s undefined AF and PF range over `StatusFlags`. -/
theorem bmivPicks {α} (r : StatusFlags → α) (c0 z0 s0 o0 : Bool)
    (hr : ∀ f : StatusFlags, r f = r ⟨c0, f.pf, f.af, z0, s0, o0⟩) :
    (Outcome.choose 1 fun af => .choose 1 fun p =>
      .ok (r ⟨c0, p.getLsbD 0, af.getLsbD 0, z0, s0, o0⟩)).PicksAll r := by
  intro P
  refine ⟨fun h f => ?_, fun h af p => h _⟩
  have := h (BitVec.ofBool f.af) (BitVec.ofBool f.pf)
  simp only [Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  rw [hr]; exact this

theorem bmivTail_run (op : BmiV) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Reg64) (σ : St) (h : Inv σ)
    (nip : BitVec 64) (x y : BitVec w.bits) :
    ((bmivTail op w d nip ⟨w.bits, x⟩ ⟨w.bits, y⟩).run (resetStep σ)).PicksAll
      (fun f => ((), bmivS op w d x y σ nip f)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hW : ∀ τ : St, τ.efer = σ.efer → τ.cs = σ.cs → ∀ v : BitVec w.bits,
      (Write_GPR (idx d) ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := update τ.gpr d.fin (wr w (τ.gpr d.fin) v) }) :=
    fun τ h1 h2 v => Write_GPR_run_w τ (h1 ▸ hlma) (h2 ▸ hcs) d w hw' v
  cases op
  · refine PicksAll.congr ?_ (bmivPicks _ false (~~~x &&& y == 0) (~~~x &&& y).msb false (fun f => rfl))
    simp only [bmivTail, BmiV.write, run_bind, Outcome.bind, run_Next_IP_write, Instr_ANDN_run, Outcome.bind_choose]
    simp only [Outcome.bind, hW, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
      run_Next_IP, run_RIP_write]
    rfl
  · refine PicksAll.congr ?_ (picks0 _ ⟨false, false, false, false, false, false⟩ (fun f => rfl))
    simp only [bmivTail, BmiV.write, run_bind, Outcome.bind, run_Next_IP_write, Instr_PDEP_eq]
    rw [hW]
    · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
        run_Next_IP, run_RIP_write]
      rfl
    all_goals rfl
  · refine PicksAll.congr ?_ (picks0 _ ⟨false, false, false, false, false, false⟩ (fun f => rfl))
    simp only [bmivTail, BmiV.write, run_bind, Outcome.bind, run_Next_IP_write, Instr_PEXT_eq]
    rw [hW]
    · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind,
        run_Next_IP, run_RIP_write]
      rfl
    all_goals rfl

/-- The spec's `op` from a register, for a decode whose fields name `d`, `v` and `s`. -/
theorem BMIV_RR_run (op : BmiV) (w : Width) (hw : w = .W32 ∨ w = .W64) (d v s : Reg64) (σ : St) (h : Inv σ)
    (hf : op.feat σ) (dc : Decode)
    (hsrc : (dc.context.rex_b4 ++ dc.context.rex_b3) ++ dc.rm = idx s)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx v) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hpp : dc.context.vex_pp = Isa.bv 2 op.pp)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step ((bmi3Form op.ops (w == .W64) false).run dc)).run σ =
      (bmivTail op w d nip ⟨w.bits, (σ.gpr v.fin).setWidth w.bits⟩ ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run
        (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmiv_conds op w hw (resetStep σ) (Inv_resetStep σ h)
    (by cases op <;> exact hf) dc.context hLL hW
  have hck := op.bad_false dc.context hpp hLL
  rw [bmivForm_rr op w hw]
  simp only [step, bmivRR, hsrc, hdst, hv, hip, hck, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_GPR_run (resetStep σ) hlma hcs, Outcome.bind, slice_low, cond_LockPrefix_run, hlock, hm, hbm, hl1,
    hwc, Bool.false_eq_true, ite_false, bmivTail, run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

/-- The body of the memory forms of `op` at width `w`. -/
def bmivRM (op : BmiV) (w : Width) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let src1 := (← Read_GPR (d.context.evex_v4 ++ d.context.vvvv) (w.bits : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if op.bad d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← bmi2WCheck w d.context) then Isa.raise 6
  if (← op.cpuid d.context) then Isa.raise 6
  if (← cond_VEX_L_1 d.context) then Isa.raise 6
  let src2 := (← Logical_Mem_Read segment effective_address (w.bits : Int))
  Next_IP_write next_ip0
  op.write w ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) src1 src2

theorem bmivForm_rm (op : BmiV) (w : Width) (hw : w = .W32 ∨ w = .W64) (d : Decode) :
    FormName.run (bmi3Form op.ops (w == .W64) true) d = bmivRM op w d := by
  rcases hw with rfl | rfl <;> cases op <;> rfl

/-- The spec's `op` from memory, up to the memory read, for a decode whose fields name `d` and `v` and
whose effective address is `addr`. -/
theorem BMIV_RM_step (op : BmiV) (w : Width) (hw : w = .W32 ∨ w = .W64) (d v : Reg64) (σ : St) (h : Inv σ)
    (hf : op.feat σ) (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm)
    {a : Width} (has : dc.address_size = a.bits)
    (hdst : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = idx d)
    (hv : dc.context.evex_v4 ++ dc.context.vvvv = idx v) (hLL : dc.context.vex_LL = Isa.bv 2 0)
    (hpp : dc.context.vex_pp = Isa.bv 2 op.pp)
    (hlock : dc.context.lock_prefix_present = false) (hW : dc.context.rex_w = Isa.bv 1 (w == .W64).toNat)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 a dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((bmi3Form op.ops (w == .W64) true).run dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (bmivTail op w d nip ⟨w.bits, (σ.gpr v.fin).setWidth w.bits⟩ r.1).run r.2 := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hm, hbm, hl1, hwc⟩ := bmiv_conds op w hw (resetStep σ) (Inv_resetStep σ h)
    (by cases op <;> exact hf) dc.context hLL hW
  have hck := op.bad_false dc.context hpp hLL
  rw [bmivForm_rm op w hw]
  simp only [step, bmivRM, hmod, hrm, has, hip, hdst, hv, hck, run_bind, run_Branch_Taken_write, run_modify,
    Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, Read_GPR_run (resetStep σ) hlma hcs, slice_low]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, hm, hbm, hl1, hwc, Bool.false_eq_true, ite_false, bmivTail,
    run_bind]
  (try simp only [run_bind, hbm, hl1, Outcome.bind, Bool.false_eq_true, ite_false])
  simp only [Outcome.bind_assoc]
  rfl

/-! ## The encoder -/

theorem bmivForm_vexOk (op : BmiV) (q m : Bool) : (bmi3Form op.ops q m).encoding.vexOk = true := by
  cases op <;> cases q <;> cases m <;> rfl

theorem bmivForm_vex (op : BmiV) (q m : Bool) :
    vexFieldsOf (bmi3Form op.ops q m) = fun v => { mmmmm := 2, L := 0, pp := op.pp, vvvv := v } := by
  funext v; cases op <;> cases q <;> cases m <;> rfl

theorem rows_bmiv_op (op : BmiV) (a w : Width) (d v : Reg w) (src : RegOrMem w) (val : Val) :
    rows (.regular a w (op.op d v src)) val =
      if a == .W64 then bmi3Rows op.ops w d src v
      else if a == .W32 then rows32 src.mem? (bmi3Rows op.ops w d src v) else [] := by
  cases op <;> cases a <;> rfl

/-- What `encode` gives for `op` from a register: `VEX.LZ.pp.0F38.W0/W1 F2/F5 /r`, laid out as
`decodeForm_run_vex` needs. -/
theorem encode_bmiv_rr (op : BmiV) (w : Width) (d v s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (op.op (.low d w) (.low v w) (.reg (.low s w)))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = bmi3Form op.ops (w == .W64) false ∧ e.bytes.length = e.ipOffset ∧
      VexLayout e ∧ e.vexF = { mmmmm := 2, L := 0, pp := op.pp, vvvv := v.num } ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.rexW = (w == .W64) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_bmiv_op] at hr
  simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hr
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [bmi3Rows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;> cases op <;>
    simp (config := {decide := true}) only [bmi3Rows, ite_true, List.mem_singleton, Place.ofReg, Place.ofRm, regNum,
      isMem, hb32, hb64] at hr <;>
    subst hr <;>
    have hl := vexRow_layout _ _ _ _ _ e hm (bmivForm_vexOk _ _ _) (Reg64.num_lt v)
      (by simp [Place.ok, Reg64.num_lt]) rfl (by cases d <;> cases s <;> trivial) (fun _ => rfl) <;>
    simp [Row.encode, vexRow, FormName.digits, form_encoding, Place.apply, Fields.finish, Fields.rex?,
      List.foldlM, bmi3Form, BmiV.ops] at hm <;>
    subst hm <;>
    refine ⟨rfl, ?_, hl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp [Fields.vexBytes]

/-- An encoding of `op` has `VEX.W` set exactly at 64 bits (`q`). -/
theorem bmiv_rexW (op : BmiV) (e : Enc) (q m : Bool) (hf : e.form = bmi3Form op.ops q m) (hl : VexLayoutA e) :
    e.fields.rexW = q := by
  obtain ⟨_, hfits, -⟩ := hl
  obtain ⟨vf, hvf, -, hWv, -⟩ := hfits.vform
  rw [hf] at hvf
  cases op <;> cases q <;> cases m <;> simp [bmi3Form, BmiV.ops, form_encoding] at hvf <;>
    exact hWv _ (by rw [← hvf])

/-- The rows of `op` from memory at address size `a`: those at 64 bits, with a `67` at 32 bits. -/
theorem bmiv_m_rowsA (op : BmiV) {a : Width} (haw : AddrW a) (w : Width) (d v : Reg w) (m : AddrExpr)
    (val : Val) (q : Row) (hq : q ∈ rows (.regular a w (op.op d v (.mem m))) val) :
    q ∈ (bmi3Rows op.ops w d (.mem m) v).map (·.withAsz (a == .W32)) := by
  rw [rows_bmiv_op] at hq
  rcases haw with rfl | rfl
  · simp only [show (Width.W32 == Width.W64) = false from rfl, show (Width.W32 == Width.W32) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true] at hq
    unfold rows32 at hq
    split at hq
    · exact hq
    · cases hq
  · simp only [show (Width.W64 == Width.W64) = true from rfl, ite_true] at hq
    have h : (bmi3Rows op.ops w d (.mem m) v).map (·.withAsz false) = bmi3Rows op.ops w d (.mem m) v := by
      unfold bmi3Rows; split <;> rfl
    show q ∈ (bmi3Rows op.ops w d (.mem m) v).map (·.withAsz false)
    rw [h]; exact hq

theorem encode_bmiv_rmA (op : BmiV) {a : Width} (haw : AddrW a) (w : Width) (d v : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular a w (op.op (.low d w) (.low v w) (.mem m))) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = bmi3Form op.ops (w == .W64) true ∧ VexLayoutA e ∧
      e.fields.asz = (a == .W32) ∧ e.vexF = { mmmmm := 2, L := 0, pp := op.pp, vvvv := v.num } ∧
      e.fields.rexW = (w == .W64) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := bmiv_m_rowsA op haw w _ _ m val r hr
  generalize (a == .W32) = a' at hr ⊢
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | simp (config := {decide := true}) [bmi3Rows] at hr
  refine ⟨hw, ?_⟩
  have hb32 : (Width.W32 == Width.W64) = false := rfl
  have hb64 : (Width.W64 == Width.W64) = true := rfl
  rcases hw with rfl | rfl <;>
    simp (config := {decide := true}) only [bmi3Rows, ite_true, List.map_cons, List.map_nil, List.mem_singleton,
      Place.ofReg, Place.ofRm, regNum, isMem, hb32, hb64] at hr <;>
    subst hr <;>
    obtain ⟨hf, hl, ha, hv, rest⟩ := encode_vex_mem_row_vvvvA val wide _ d.num (Reg64.num_lt d) v.num
      (Reg64.num_lt v) m (bmi3Form_digits _ _ _) (bmivForm_vexOk _ _ _) (by cases op <;> rfl)
      (by cases op <;> rfl) a' e hm <;>
    exact ⟨hf, hl, ha, by rw [hv, bmivForm_vex], bmiv_rexW op e _ _ hf hl, wide, rest⟩

/-! ## Matches -/

/-- The feature each one's forms check holds wherever the instruction may run. -/
theorem bmiv_feature (op : BmiV) {a : Width} (w : Width) (d v : Reg w) (src : RegOrMem w) :
    ∀ F : Features, (Instr.regular a w (op.op d v src)).features ≤ F → ∀ σ, Inv σ F → op.feat σ := by
  intro F hF σ h
  cases op
  · exact h.bmi1 (hF.2.2.2.2.1 rfl)
  · exact h.bmi2 (hF.2.2.2.1 rfl)
  · exact h.bmi2 (hF.2.2.2.1 rfl)

/-- Kraken's `op` into `d` of `v` and `s` matches Intel's spec at 32 and 64 bits, any registers. -/
theorem bmiv_rr_matches (op : BmiV) (w : Width) (d v s : Reg64) :
    MatchesSDM (.regular .W64 w (op.op (.low d w) (.low v w) (.reg (.low s w)))) := by
  refine matches_of_stepAllWithG Sdm.runAtV StatusFlags _ _ (bmiv_feature op w _ _ _)
    (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hf => ⟨?_⟩)
    (fun p choice e he σ hσ hp hrip =>
      Sdm.run_eq_vex e p σ hσ hp hrip (encode_bmiv_rr op w d v s choice _ e he).2.2.2.1)
  obtain ⟨hw, hform, hlen, -, hvf, hrm, hR, hB, hW⟩ := encode_bmiv_rr op w d v s choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : (σ.gpr v.fin).setWidth w.bits = s₀.regs.get (.low v w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hy : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, ← hrel.gpr]
  have hrun : Sdm.runAtV e p.lower.toBitVec σ =
      (bmivTail op w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low v w)⟩ ⟨w.bits, s₀.regs.get (.low s w)⟩).run
        (resetStep σ) := by
    simp only [Sdm.runAtV, hform]
    rw [BMIV_RR_run op w hw d v s σ hinv hf _
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hB, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, Enc.decode, ctxV, hrm, hR, Option.getD_some]; rfl)
      (by simp only [Enc.decodeV, ctxV, ctx0, hvf]; exact idx_vvvv v)
      (by simp only [Enc.decodeV, ctxV, hvf]) (by simp only [Enc.decodeV, ctxV, hvf]) rfl
      (by simp only [Enc.decodeV, ctxV, hW]) p.upper.toBitVec (by rw [← hu]; rfl), hx, hy]
  refine ⟨fun f => bmivS op w d (s₀.regs.get (.low v w)) (s₀.regs.get (.low s w)) σ p.upper.toBitVec f,
    fun f => bmivK op w d (s₀.regs.get (.low v w)) (s₀.regs.get (.low s w)) s₀ p.upper f, ?_,
    fun f => bmiv_rel op w hw' d _ _ s₀ σ p.upper _ f hinv hrel, interp_bmiv_rr op w d v s s₀ p⟩
  rw [hrun]; exact bmivTail_run op w hw d σ hinv _ _ _

/-- Kraken's `op` into `d` of `v` and memory matches Intel's spec at 32 and 64 bits, for every memory
operand in scope, at either address size. -/
theorem bmiv_rm_matchesA (op : BmiV) {a : Width} (haw : AddrW a) (w : Width) (d v : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular a w (op.op (.low d w) (.low v w) (.mem m))) := by
  refine matches_of_memAllWithG Sdm.runAtVA StatusFlags _ _ (bmiv_feature op w _ _ _)
    (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hf => ⟨?_⟩)
    (runsAs_vexA _ fun p choice e he => (encode_bmiv_rmA op haw w d v m choice _ e he).2.2.1)
  obtain ⟨hw, hform, -, hasz, hvf, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_bmiv_rmA op haw w d v m choice _ e he
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) a haw
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := BMIV_RM_step op w hw d v σ hinv hf (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (Enc.addressSize_eq e haw hasz)
    (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, hrm, hR, Option.getD_some]; rfl)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvf]; exact idx_vvvv v)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) (by simp only [Enc.decodeVA, ctxVA, ctxV, hvf]) rfl
    (by simp only [Enc.decodeVA, ctxVA, ctxV, hW]) _ _ _ rfl hEA
  have hx : (σ.gpr v.fin).setWidth w.bits = s₀.regs.get (.low v w) := by rw [Reg64s.get_low, ← hrel.gpr]
  rw [hx] at hstep
  refine ⟨resetStep σ, w, seg, memAddrA a s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    bmivTail op w d p.upper.toBitVec ⟨w.bits, s₀.regs.get (.low v w)⟩,
    fun i f => bmivS op w d (s₀.regs.get (.low v w)) (BitVec.ofInt w.bits i) σ p.upper.toBitVec f,
    fun i f => bmivK op w d (s₀.regs.get (.low v w)) (BitVec.ofInt w.bits i) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtVA, hform]; exact hstep, interp_bmiv_rm op a w d v m s₀ p dp hdp,
    fun i _ => ⟨bmivTail_run op w hw d σ hinv _ _ _, fun f => ?_⟩⟩
  exact bmiv_rel op w hw' d _ _ s₀ σ p.upper _ f hinv hrel

/-! ## Every encodable `andn`, `pdep` and `pext` -/

theorem bmiv_placeable (op : BmiV) (w : Width) (hw : w = .W32 ∨ w = .W64) (d v : Reg w) (src : RegOrMem w) :
    Placeable (.regular .W64 w (op.op d v src)) :=
  placeable_of_one_row _ (vexRow (bmi3Form op.ops (w == .W64) (isMem src)) (regNum v).1 [.ofReg d, .ofRm src])
    fun val => by rw [rows_bmiv_op]; rcases hw with rfl | rfl <;> rfl

/-- Every `op` at 32 or 64 bits, from a register or an in-scope memory operand, has `MatchesSDM` and
`Placeable`. -/
theorem bmiv_proved (op : BmiV) (w : Width) (d v : Reg w) (src : RegOrMem w)
    (h : (w == .W32 || w == .W64) = true) :
    MatchesSDM (.regular .W64 w (op.op d v src)) ∧ Placeable (.regular .W64 w (op.op d v src)) := by
  have hw : w = .W32 ∨ w = .W64 := by
    cases w <;> first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
  refine ⟨?_, bmiv_placeable op w hw d v src⟩
  cases d with
  | low d _ =>
    cases v with
    | low v _ =>
      rcases src with s | m
      · cases s with
        | low s _ => exact bmiv_rr_matches op w d v s
        | _ => exact absurd hw' id
      · exact bmiv_rm_matchesA op (.inr rfl) w d v m
    | _ => exact absurd hw' id
  | _ => exact absurd hw' id

/-- Every `op` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory operand in
scope there (`memInScope32`), at 32 or 64 bits, it has the row at 64 bits with a `67` before the VEX
prefix, and otherwise none. -/
theorem bmiv32_proved (op : BmiV) (w : Width) (d v : Reg w) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (op.op d v src)) ∧ Placeable (.regular .W32 w (op.op d v src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (op.op d v src)) val = rows32 src.mem? (bmi3Rows op.ops w d src v) :=
    fun val => by rw [rows_bmiv_op]; rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with s | m
    · cases h
    · by_cases hw : w = .W32 ∨ w = .W64
      · have hw' : Wide w := by rcases hw with rfl | rfl <;> trivial
        cases d with
        | low d _ =>
          cases v with
          | low v _ =>
            refine ⟨bmiv_rm_matchesA op (.inl rfl) w d v m, ?_⟩
            rcases hw with rfl | rfl <;>
              exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
          | _ => exact absurd hw' id
        | _ => exact absurd hw' id
      · exact matches_of_no_rows _ fun val => by
          rw [hrows]; unfold rows32; rw [h]
          cases w <;> first | exact absurd (.inl rfl) hw | exact absurd (.inr rfl) hw | rfl

end KrakenSDM.Spec
