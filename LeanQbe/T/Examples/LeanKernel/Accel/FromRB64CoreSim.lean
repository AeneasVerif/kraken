/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Base
public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Lemmas

/-!
# Pre-`OptPasses` `CoreOp` & Direct-Emit `OptOp` Single-Step Simulation (`FromRB64CoreSim`)

Forward simulation for every lowered non-call/non-return `CoreOp` instruction plus
`QbeToRB64.Emit`'s 3 pre-`OptPasses` direct instructions (`cmp` at `.w64`, `cmpi`, `subi`), built
directly on the multi-step combinators in `FromRB64Lemmas` with zero matcher/split-bomb bloat.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.FromRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.Examples.LeanKernel.Accel

/-- Shared postcondition for non-call/non-return `CoreOp` simulation. -/
public abbrev CoreSimPost (m : FlatMod0) (fn : RB64.FnInfo) (pcOff : List Nat)
    (s s' : AVM.State) (st : ExecState) (chunk : List Instr0) (ci : CoreOp) : Prop :=
  ∃ lr' mem' pc',
    LqbReachIn m chunk.length st { st with pc := pc', regs := lr', mem := mem' } ∧
    RegsRel fn.numSlots.toNat s'.frame lr' ∧
    MemRel mem' s'.mem ∧
    s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
    ((s'.pc = s.pc + 1 ∧ pc' = st.pc + chunk.length ∧
        Instr.isTerminator (.core ci) = false) ∨
     (fn.entry.toNat ≤ s'.pc ∧ s'.pc < fn.entry.toNat + fn.codeLen.toNat ∧
      pc' = nthNat pcOff (s'.pc - fn.entry.toNat)))

private theorem u64_ne_zero_beq_false {x : UInt64} (h : x ≠ 0) :
    Nat.beq x.toNat 0 = false :=
  Bool.eq_false_iff.mpr fun ht => h (UInt64.toNat_inj.mp (Nat.beq_eq.mp ht))

private theorem u64_and31_lt32 (x : UInt64) : (x &&& 31).toNat < 32 := by
  rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 5 - 1) < 32
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

private theorem u8_and31_toUInt64_toNat (amt : UInt8) :
    (amt &&& 31).toUInt64.toNat = amt.toNat % 32 := by
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod amt.toNat 5

private theorem u8_and63_toUInt64_toNat (amt : UInt8) :
    (amt &&& 63).toUInt64.toNat = amt.toNat % 64 := by
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod amt.toNat 6

private theorem coreSim_of_slot {m : FlatMod0} {fn : RB64.FnInfo} {pcOff : List Nat}
    {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {d : Slot} {v : UInt64} (hmem : MemRel st.mem s.mem)
    (hs' : s' = { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v })
    (hnt : Instr.isTerminator (.core ci) = false)
    (hrun : ∃ lr',
      LqbReachIn m chunk.length st { st with pc := st.pc + chunk.length, regs := lr' } ∧
      RegsRel fn.numSlots.toNat (AVM.frameSet s.frame d v) lr') :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  subst hs'; obtain ⟨lr', hreach, hrr⟩ := hrun
  exact ⟨lr', st.mem, st.pc + chunk.length, hreach, hrr, hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem reach_bin1_slot {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns op : Nat} {d a b : Slot} {v : UInt64} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (hop : opKind op = .binOp)
    (hd : d.toNat < ns) (ha : a.toNat < ns) (hb : b.toNat < ns)
    (hslice : LqbSliceAt fn0.code st.pc [mkBin op d.toNat a.toNat b.toNat])
    (hev : evalBinOp op (AVM.frameGet frame a).toNat (AVM.frameGet frame b).toNat = v.toNat) :
    ∃ lr',
      LqbReachIn m 1 st { st with pc := st.pc + 1, regs := lr' } ∧
      RegsRel ns (AVM.frameSet frame d v) lr' := by
  have hi0 : getInstr? fn0.code st.pc = some (mkBin op d.toNat a.toNat b.toNat) := by
    simpa using hslice 0 (by simp)
  have hr1 := reach_bin hfn hi0 hop (by omega) (by omega) (by omega)
  simp only [AVM.frameGet] at hev
  rw [hregs.2.2 a.toNat ha, hregs.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod, hev] at hr1
  exact ⟨_, hr1, regsRel_set_slot hregs hd v⟩

private theorem coreSim_rr {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {op : Nat} {d a b : Slot} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat) &&
      decide (b.toNat < fn.numSlots.toNat)) = true)
    (hl : some [mkBin op d.toNat a.toNat b.toNat] = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } = .next s')
    (hnt : Instr.isTerminator (.core ci) = false)
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (AVM.frameGet s.frame b).toNat = v.toNat) :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  cases hl; injection hexec with hexec
  exact coreSim_of_slot hmem hexec.symm hnt
    (reach_bin1_slot hfn hr hregs hop hwf.1.1 hwf.1.2 hwf.2 hslice hev)

private theorem coreSim_rrZw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {op : Nat} {d a b : Slot} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat) &&
      decide (b.toNat < fn.numSlots.toNat)) = true)
    (hl : some (mkBin op d.toNat a.toNat b.toNat :: emitMask32 d.toNat fn.numSlots.toNat) =
      some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d (v &&& mask32) } = .next s')
    (hnt : Instr.isTerminator (.core ci) = false)
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (AVM.frameGet s.frame b).toNat = v.toNat) :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  cases hl; injection hexec with hexec
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop
    (chunk1 := [mkBin op d.toNat a.toNat b.toNat]) hslice
  obtain ⟨lr1, hpre, hrr1⟩ := reach_bin1_slot hfn hr hregs hop hwf.1.1 hwf.1.2 hwf.2 hsl1 hev
  exact coreSim_of_slot hmem hexec.symm hnt (reach_append_mask32 hfn hr hwf.1.1 hsl2 hpre hrr1)

private theorem coreSim_imm64 {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {op : Nat} {d a : Slot} {imm v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat)) = true)
    (hl : some (emitConst64 fn.numSlots.toNat imm ++
      [mkBin op d.toNat a.toNat fn.numSlots.toNat]) = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } = .next s')
    (hnt : Instr.isTerminator (.core ci) = false)
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat imm.toNat = v.toNat) :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  cases hl; injection hexec with hexec
  exact coreSim_of_slot hmem hexec.symm hnt
    (reach_const64_binop hfn hr hregs hop hwf.1 hwf.2 hslice hev)

private theorem coreSim_shImm64 {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {op : Nat} {d a : Slot} {amt : UInt8} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hwf : ((decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat)) &&
      decide (amt.toNat < 64)) = true)
    (hl : some [mkConstLo fn.numSlots.toNat (amt.toNat % 64),
      mkBin op d.toNat a.toNat fn.numSlots.toNat] = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } = .next s')
    (hnt : Instr.isTerminator (.core ci) = false)
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (amt.toNat % 64) = v.toNat) :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  cases hl; injection hexec with hexec
  exact coreSim_of_slot hmem hexec.symm hnt
    (reach_constLo_bin_rhs hfn hr hregs hop hwf.1.1 hwf.1.2 (by unfold u32Mod; omega) hslice hev)

private theorem coreSim_divTrap {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {op : Nat} {d a b : Slot} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat) &&
      decide (b.toNat < fn.numSlots.toNat)) = true)
    (hl : some [mkBin op d.toNat a.toNat b.toNat] = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : (if AVM.frameGet s.frame b == 0 then AVM.StepResult.trap
      else .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }) = .next s')
    (hnt : Instr.isTerminator (.core ci) = false)
    (hev : AVM.frameGet s.frame b ≠ 0 →
      evalBinOp op (AVM.frameGet s.frame a).toNat (AVM.frameGet s.frame b).toNat = v.toNat) :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  by_cases h0 : (AVM.frameGet s.frame b == 0) = true
  · simp only [h0, ↓reduceIte] at hexec; cases hexec
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hexec
    exact coreSim_rr hfn hr hregs hmem hop hwf hl hslice hexec hnt
      (hev fun hz => h0 (beq_iff_eq.mpr hz))

private theorem reach_shift32_var {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns op : Nat} {d a b : Slot} {v : UInt64} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (hop : opKind op = .binOp)
    (hd : d.toNat < ns) (ha : a.toNat < ns) (hb : b.toNat < ns)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo ns 31, mkBin opBand ns b.toNat ns, mkBin op d.toNat a.toNat ns])
    (hev : evalBinOp op (AVM.frameGet frame a).toNat
      (AVM.frameGet frame b &&& 31).toNat = v.toNat) :
    ∃ lr',
      LqbReachIn m 3 st { st with pc := st.pc + 3, regs := lr' } ∧
      RegsRel ns (AVM.frameSet frame d v) lr' := by
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 31) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opBand ns b.toNat ns) := by
    simpa using hslice 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkBin op d.toNat a.toNat ns) := by
    simpa using hslice 2 (by simp)
  have s1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 31 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 (by omega)
  let r1 := setNat st.regs ns 31
  have hrr1 := regsRel_set_scratch hregs (Nat.le_refl ns) (v := 31)
  have s2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl (by omega) (by omega) (by omega)
  have hsh : evalBinOp opBand (nthNat r1 b.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      (AVM.frameGet frame b &&& 31).toNat := by
    rw [hrr1.2.2 b.toNat hb, u64_toNat_mod, nthNat_setNat_eq _ _ _ (by have := hregs.2.1; omega),
      show (31 : Nat) % u64Mod = (31 : UInt64).toNat by decide]
    exact band_eq_u64 _ 31
  rw [hsh] at s2
  let r2 := setNat r1 ns (AVM.frameGet frame b &&& 31).toNat
  have hrr2 := regsRel_set_scratch hrr1 (Nat.le_refl ns) (v := (AVM.frameGet frame b &&& 31).toNat)
  have s3 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
    hfn hi2 hop (by omega) (by omega) (by omega)
  have hra : nthNat r2 a.toNat = (AVM.frameGet frame a).toNat := hrr2.2.2 a.toNat ha
  rw [hra, u64_toNat_mod,
    nthNat_setNat_eq _ _ _ (by simp [r1, setNat_length, hregs.2.1]), u64_toNat_mod, hev] at s3
  exact ⟨setNat r2 d.toNat v.toNat,
    by simpa only [Nat.add_assoc] using (s1.trans s2).trans s3, regsRel_set_slot hrr2 hd v⟩

private theorem reach_shl_hi {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns sh : Nat} {a : Slot} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (ha : a.toNat < ns) (hsh : sh < 64)
    (hslice : LqbSliceAt fn0.code st.pc [mkConstLo ns sh, mkBin opShl (ns + 1) a.toNat ns]) :
    let r2 := setNat (setNat st.regs ns sh) (ns + 1)
      (AVM.frameGet frame a <<< UInt64.ofNat sh).toNat
    LqbReachIn m 2 st { st with pc := st.pc + 2, regs := r2 } ∧
    RegsRel ns frame r2 ∧
    nthNat r2 ns = sh ∧
    nthNat r2 (ns + 1) = (AVM.frameGet frame a <<< UInt64.ofNat sh).toNat := by
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns sh) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opShl (ns + 1) a.toNat ns) := by
    simpa using hslice 1 (by simp)
  have s0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns sh } := by
    simpa [Nat.mod_eq_of_lt (by unfold u32Mod; omega : sh < u32Mod)] using
      reach_constLo hfn hi0 (by omega)
  let r1 := setNat st.regs ns sh
  have hrr1 := regsRel_set_scratch hregs (Nat.le_refl ns) (v := sh)
  have s1 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl (by omega) (by omega) (by omega)
  have hshU : (UInt64.ofNat sh).toNat = sh := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)
  have hv1 : evalBinOp opShl (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      (AVM.frameGet frame a <<< UInt64.ofNat sh).toNat := by
    rw [hrr1.2.2 a.toNat ha, u64_toNat_mod, nthNat_setNat_eq _ _ _ (by have := hregs.2.1; omega),
      Nat.mod_eq_of_lt (by unfold u64Mod; omega : sh < u64Mod)]
    simp only [evalBinOp, AVM.frameGet, UInt64.toNat_shiftLeft, hshU, Nat.mod_eq_of_lt hsh]; rfl
  rw [hv1] at s1
  refine ⟨by simpa only [Nat.add_assoc] using s0.trans s1,
    regsRel_set_scratch hrr1 (by omega : ns ≤ ns + 1)
      (v := (AVM.frameGet frame a <<< UInt64.ofNat sh).toNat),
    by rw [nthNat_setNat_ne _ _ _ _ (by omega),
         nthNat_setNat_eq _ _ _ (by have := hregs.2.1; omega)],
    nthNat_setNat_eq _ _ _ (by simp [setNat_length, hregs.2.1])⟩

private theorem coreSim_srazw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {d a b : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat) &&
      decide (b.toNat < fn.numSlots.toNat)) = true)
    (hl : some ([mkConstLo fn.numSlots.toNat 32,
      mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
      mkConstLo (fn.numSlots.toNat + 2) 31,
      mkBin opBand (fn.numSlots.toNat + 2) b.toNat (fn.numSlots.toNat + 2),
      mkBin opAdd fn.numSlots.toNat fn.numSlots.toNat (fn.numSlots.toNat + 2),
      mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat] ++
      emitMask32 d.toNat fn.numSlots.toNat) = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          (evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) } = .next s') :
    CoreSimPost m fn pcOff s s' st chunk (.srazw d a b) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨hd, ha⟩, hb⟩ := hwf
  cases hl; injection hexec with hexec; subst hexec
  let ns := fn.numSlots.toNat
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  obtain ⟨hsl_pre, hsl_mid⟩ := lqbSliceAt_drop
    (chunk1 := [mkConstLo ns 32, mkBin opShl (ns + 1) a.toNat ns]) hsl1
  obtain ⟨s01, hrr2, hr2_t0, hr2_t1⟩ := reach_shl_hi hfn hr hregs ha (by decide) hsl_pre
  let r2 := setNat (setNat st.regs ns 32) (ns + 1)
    (AVM.frameGet s.frame a <<< UInt64.ofNat 32).toNat
  have hr2len : r2.length = ns + 3 := by simp [r2, setNat_length, hregs.2.1]; rfl
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkConstLo (ns + 2) 31) := by
    simpa using hsl_mid 0 (by simp)
  have hi3 : getInstr? fn0.code (st.pc + 3) = some (mkBin opBand (ns + 2) b.toNat (ns + 2)) := by
    simpa [Nat.add_assoc] using hsl_mid 1 (by simp)
  have hi4 : getInstr? fn0.code (st.pc + 4) = some (mkBin opAdd ns ns (ns + 2)) := by
    simpa [Nat.add_assoc] using hsl_mid 2 (by simp)
  have hi5 : getInstr? fn0.code (st.pc + 5) = some (mkBin opAshr d.toNat (ns + 1) ns) := by
    simpa [Nat.add_assoc] using hsl_mid 3 (by simp)
  have s2 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
      { st with pc := st.pc + 3, regs := setNat r2 (ns + 2) 31 } := by
    simpa [u32Mod, Nat.add_assoc] using
      reach_constLo (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 (by omega)
  let r3 := setNat r2 (ns + 2) 31
  have hrr3 := regsRel_set_scratch hrr2 (by omega : ns ≤ ns + 2) (v := 31)
  have s3 := reach_bin (st := { st with pc := st.pc + 3, regs := r3 })
    hfn hi3 rfl (by omega) (by omega) (by omega)
  have hv3 : evalBinOp opBand (nthNat r3 b.toNat % u64Mod) (nthNat r3 (ns + 2) % u64Mod) =
      (AVM.frameGet s.frame b &&& 31).toNat := by
    rw [hrr3.2.2 b.toNat hb, u64_toNat_mod, nthNat_setNat_eq _ _ _ (by omega),
      show (31 : Nat) % u64Mod = (31 : UInt64).toNat by decide]
    exact band_eq_u64 _ 31
  rw [hv3] at s3
  let r4 := setNat r3 (ns + 2) (AVM.frameGet s.frame b &&& 31).toNat
  have hrr4 := regsRel_set_scratch hrr3 (by omega : ns ≤ ns + 2)
    (v := (AVM.frameGet s.frame b &&& 31).toNat)
  have s4 := reach_bin (st := { st with pc := st.pc + 4, regs := r4 })
    hfn hi4 rfl (by omega) (by omega) (by omega)
  let shU := (32 : UInt64) + (AVM.frameGet s.frame b &&& 31)
  have hv4 : evalBinOp opAdd (nthNat r4 ns % u64Mod) (nthNat r4 (ns + 2) % u64Mod) =
      shU.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega), hr2_t0,
      nthNat_setNat_eq _ _ _ (by simp [r3, setNat_length, hr2len]), u64_toNat_mod]
    simp [evalBinOp, shU, UInt64.toNat_add, u64Mod]
  rw [hv4] at s4
  let r5 := setNat r4 ns shU.toNat
  have hrr5 := regsRel_set_scratch hrr4 (Nat.le_refl ns) (v := shU.toNat)
  have s5 := reach_bin (st := { st with pc := st.pc + 5, regs := r5 })
    hfn hi5 rfl (by omega) (by omega) (by omega)
  let vash := evalSra64 (AVM.frameGet s.frame a <<< 32) shU
  have hv5 : evalBinOp opAshr (nthNat r5 (ns + 1) % u64Mod) (nthNat r5 ns % u64Mod) =
      vash.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_ne _ _ _ _ (by omega), hr2_t1, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by simp [r4, r3, setNat_length, hr2len]), u64_toNat_mod]
    exact ashr64_eq_evalSra64 _ shU
  rw [hv5] at s5
  have hsh_and : shU &&& 63 = shU := by
    apply UInt64.toNat_inj.mp
    have h31 := u64_and31_lt32 (AVM.frameGet s.frame b)
    have hshlt : shU.toNat < 64 := by
      simp only [shU, UInt64.toNat_add]; rw [show (32 : UInt64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt64.toNat_and]; change shU.toNat &&& (2 ^ 6 - 1) = shU.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hshlt]
  have hvash_eq : (vash &&& mask32) = evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) :=
    by simp [vash, evalSra64, evalSrazw, hsh_and, shU]
  have hpre : LqbReachIn m 6 st { st with pc := st.pc + 6, regs := setNat r5 d.toNat vash.toNat } :=
    by simpa [Nat.add_assoc] using (((s01.trans s2).trans s3).trans s4).trans s5
  exact coreSim_of_slot hmem (by rw [hvash_eq]) rfl
    (reach_append_mask32 hfn hr hd hsl2 hpre (regsRel_set_slot hrr5 hd vash))

private theorem coreSim_sraiw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0}
    {d a : Slot} {amt : UInt8}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hwf : ((decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat)) &&
      decide (amt.toNat < 32)) = true)
    (hl : some [mkConstLo fn.numSlots.toNat 32,
      mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
      mkConstLo fn.numSlots.toNat (32 + amt.toNat % 32),
      mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat] = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (evalSraiw amt (AVM.frameGet s.frame a)) } = .next s') :
    CoreSimPost m fn pcOff s s' st chunk (.sraiw d a amt) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨hd, ha⟩, _⟩ := hwf
  cases hl; injection hexec with hexec; subst hexec
  let ns := fn.numSlots.toNat
  obtain ⟨hsl_pre, hsl_post⟩ := lqbSliceAt_drop
    (chunk1 := [mkConstLo ns 32, mkBin opShl (ns + 1) a.toNat ns]) hslice
  obtain ⟨s01, hrr2, _, hr2_t1⟩ := reach_shl_hi hfn hr hregs ha (by decide) hsl_pre
  let r2 := setNat (setNat st.regs ns 32) (ns + 1)
    (AVM.frameGet s.frame a <<< UInt64.ofNat 32).toNat
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkConstLo ns (32 + amt.toNat % 32)) := by
    simpa using hsl_post 0 (by simp)
  have hi3 : getInstr? fn0.code (st.pc + 3) = some (mkBin opAshr d.toNat (ns + 1) ns) := by
    simpa [Nat.add_assoc] using hsl_post 1 (by simp)
  have s2 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
      { st with pc := st.pc + 3, regs := setNat r2 ns (32 + amt.toNat % 32) } := by
    simpa [Nat.mod_eq_of_lt (by unfold u32Mod; omega : 32 + amt.toNat % 32 < u32Mod),
      Nat.add_assoc] using
      reach_constLo (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 (by omega)
  let r3 := setNat r2 ns (32 + amt.toNat % 32)
  have hrr3 := regsRel_set_scratch hrr2 (Nat.le_refl ns) (v := 32 + amt.toNat % 32)
  have s3 := reach_bin (st := { st with pc := st.pc + 3, regs := r3 })
    hfn hi3 rfl (by omega) (by omega) (by omega)
  have hv3 : evalBinOp opAshr (nthNat r3 (ns + 1) % u64Mod) (nthNat r3 ns % u64Mod) =
      (evalSraiw amt (AVM.frameGet s.frame a)).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hr2_t1, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by simp [r2, setNat_length, hregs.2.1]; omega),
      Nat.mod_eq_of_lt (by unfold u64Mod; omega)]
    let shU : UInt64 := 32 + (amt &&& 31).toUInt64
    have hshU : shU.toNat = 32 + amt.toNat % 32 := by
      simp only [shU, UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl,
        u8_and31_toUInt64_toNat amt]; exact Nat.mod_eq_of_lt (by omega)
    have hsh_and : shU &&& 63 = shU := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and]
      change shU.toNat &&& (2 ^ 6 - 1) = shU.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    rw [← hshU]; change ashr64 _ shU.toNat = _
    rw [ashr64_eq_evalSra64, evalSra64, evalSraiw, hsh_and]; rfl
  rw [hv3] at s3
  exact coreSim_of_slot hmem rfl rfl
    ⟨setNat r3 d.toNat (evalSraiw amt (AVM.frameGet s.frame a)).toNat,
     by simpa only [List.length_cons, List.length_nil, Nat.add_assoc] using (s01.trans s2).trans s3,
     regsRel_set_slot hrr3 hd _⟩

private theorem coreSim_sext {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {d a : Slot} {sh : UInt8}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hsh : sh.toNat < 64)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (a.toNat < fn.numSlots.toNat)) = true)
    (hl : some [mkConstLo fn.numSlots.toNat sh.toNat,
      mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
      mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat] = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (sext64 sh (AVM.frameGet s.frame a)).toUInt64 } =
      .next s')
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨hd, ha⟩ := hwf
  cases hl; injection hexec with hexec; subst hexec
  let ns := fn.numSlots.toNat
  obtain ⟨hsl_pre, hsl_post⟩ := lqbSliceAt_drop
    (chunk1 := [mkConstLo ns sh.toNat, mkBin opShl (ns + 1) a.toNat ns]) hslice
  obtain ⟨s01, hrr2, hr2_t0, hr2_t1⟩ := reach_shl_hi hfn hr hregs ha hsh hsl_pre
  let r2 := setNat (setNat st.regs ns sh.toNat) (ns + 1)
    (AVM.frameGet s.frame a <<< UInt64.ofNat sh.toNat).toNat
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkBin opAshr d.toNat (ns + 1) ns) := by
    simpa using hsl_post 0 (by simp)
  have s2 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
    hfn hi2 rfl (by omega) (by omega) (by omega)
  have hu64 : UInt64.ofNat sh.toNat = sh.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh.toNat < 2 ^ 64)]
  have hv2 : evalBinOp opAshr (nthNat r2 (ns + 1) % u64Mod) (nthNat r2 ns % u64Mod) =
      (sext64 sh (AVM.frameGet s.frame a)).toUInt64.toNat := by
    rw [hr2_t1, hu64, u64_toNat_mod, hr2_t0, Nat.mod_eq_of_lt (by unfold u64Mod; omega)]
    have hshU : sh.toUInt64.toNat = sh.toNat := UInt8.toNat_toUInt64 sh
    have hsh_and : sh.toUInt64 &&& 63 = sh.toUInt64 := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and, hshU]
      change sh.toNat &&& (2 ^ 6 - 1) = sh.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hsh]
    rw [← hshU]; change ashr64 _ sh.toUInt64.toNat = _
    rw [ashr64_eq_evalSra64, evalSra64, sext64, hsh_and]
  rw [hv2] at s2
  exact coreSim_of_slot hmem rfl hnt
    ⟨setNat r2 d.toNat (sext64 sh (AVM.frameGet s.frame a)).toUInt64.toNat,
     by simpa only [List.length_cons, List.length_nil, Nat.add_assoc] using s01.trans s2,
     regsRel_set_slot hrr2 hd _⟩

private theorem reach_ceq_zero {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns : Nat} {c : Slot} {frame : List UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hregs : RegsRel ns frame st.regs) (hc : c.toNat < ns)
    (hslice : LqbSliceAt fn0.code st.pc [mkConstLo ns 0, mkBin opCeq ns c.toNat ns]) :
    let r2 := setNat (setNat st.regs ns 0) ns (if AVM.frameGet frame c == 0 then 1 else 0)
    LqbReachIn m 2 st { st with pc := st.pc + 2, regs := r2 } ∧ RegsRel ns frame r2 := by
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 0) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opCeq ns c.toNat ns) := by
    simpa using hslice 1 (by simp)
  have s0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 0 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 (by omega)
  let r1 := setNat st.regs ns 0
  have hrr1 := regsRel_set_scratch hregs (Nat.le_refl ns) (v := 0)
  have s1 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl (by omega) (by omega) (by omega)
  have hv1 : evalBinOp opCeq (nthNat r1 c.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      if AVM.frameGet frame c == 0 then 1 else 0 := by
    rw [hrr1.2.2 c.toNat hc, u64_toNat_mod, nthNat_setNat_eq _ _ _ (by have := hregs.2.1; omega)]
    simp only [evalBinOp, u64_toNat_mod, Nat.zero_mod]
    change (if Nat.beq (AVM.frameGet frame c).toNat 0 then 1 else 0) = _
    by_cases h : AVM.frameGet frame c = 0 <;> simp [h, u64_ne_zero_beq_false]
  rw [hv1] at s1
  exact ⟨by simpa [Nat.add_assoc] using s0.trans s1, regsRel_set_scratch hrr1 (Nat.le_refl ns)⟩

private theorem coreSim_select {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0} {d c a b : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (c.toNat < fn.numSlots.toNat) &&
      decide (a.toNat < fn.numSlots.toNat) && decide (b.toNat < fn.numSlots.toNat)) = true)
    (hl : some [mkConstLo fn.numSlots.toNat 0,
      mkBin opCeq fn.numSlots.toNat c.toNat fn.numSlots.toNat,
      mkConstLo (fn.numSlots.toNat + 1) 0,
      mkBin opSub fn.numSlots.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat,
      mkBin opBxor (fn.numSlots.toNat + 1) a.toNat b.toNat,
      mkBin opBand (fn.numSlots.toNat + 1) (fn.numSlots.toNat + 1) fn.numSlots.toNat,
      mkBin opBxor d.toNat a.toNat (fn.numSlots.toNat + 1)] = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          (if AVM.frameGet s.frame c != 0 then AVM.frameGet s.frame a
            else AVM.frameGet s.frame b) } = .next s') :
    CoreSimPost m fn pcOff s s' st chunk (.select d c a b) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨hd, hc⟩, ha⟩, hb⟩ := hwf
  cases hl; injection hexec with hexec; subst hexec
  let ns := fn.numSlots.toNat
  let isZero : Bool := AVM.frameGet s.frame c == 0
  obtain ⟨hsl_pre, hsl_rest⟩ := lqbSliceAt_drop
    (chunk1 := [mkConstLo ns 0, mkBin opCeq ns c.toNat ns]) hslice
  obtain ⟨s01, hrr2⟩ := reach_ceq_zero hfn hr hregs hc hsl_pre
  let r1 := setNat st.regs ns 0
  let r2 := setNat r1 ns (if isZero then 1 else 0)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkConstLo (ns + 1) 0) := by
    simpa using hsl_rest 0 (by simp)
  have hi3 : getInstr? fn0.code (st.pc + 3) = some (mkBin opSub ns (ns + 1) ns) := by
    simpa [Nat.add_assoc] using hsl_rest 1 (by simp)
  have hi4 : getInstr? fn0.code (st.pc + 4) = some (mkBin opBxor (ns + 1) a.toNat b.toNat) := by
    simpa [Nat.add_assoc] using hsl_rest 2 (by simp)
  have hi5 : getInstr? fn0.code (st.pc + 5) = some (mkBin opBand (ns + 1) (ns + 1) ns) := by
    simpa [Nat.add_assoc] using hsl_rest 3 (by simp)
  have hi6 : getInstr? fn0.code (st.pc + 6) = some (mkBin opBxor d.toNat a.toNat (ns + 1)) := by
    simpa [Nat.add_assoc] using hsl_rest 4 (by simp)
  have s2 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
      { st with pc := st.pc + 3, regs := setNat r2 (ns + 1) 0 } := by
    simpa [u32Mod, Nat.add_assoc] using
      reach_constLo (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 (by omega)
  let r3 := setNat r2 (ns + 1) 0
  have hrr3 := regsRel_set_scratch hrr2 (by omega : ns ≤ ns + 1) (v := 0)
  have s3 := reach_bin (st := { st with pc := st.pc + 3, regs := r3 })
    hfn hi3 rfl (by omega) (by omega) (by omega)
  let msk : UInt64 := if isZero then RB64.mask64 else 0
  have hv3 : evalBinOp opSub (nthNat r3 (ns + 1) % u64Mod) (nthNat r3 ns % u64Mod) =
      msk.toNat := by
    rw [nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length, hregs.2.1]; omega),
      nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r1, setNat_length, hregs.2.1]; omega)]
    dsimp only [msk]; cases isZero <;> decide
  rw [hv3] at s3
  let r4 := setNat r3 ns msk.toNat
  have hrr4 := regsRel_set_scratch hrr3 (Nat.le_refl ns) (v := msk.toNat)
  have s4 := reach_bin (st := { st with pc := st.pc + 4, regs := r4 })
    hfn hi4 rfl (by omega) (by omega) (by omega)
  let xab := AVM.frameGet s.frame a ^^^ AVM.frameGet s.frame b
  have hv4 : evalBinOp opBxor (nthNat r4 a.toNat % u64Mod) (nthNat r4 b.toNat % u64Mod) =
      xab.toNat := by
    rw [hrr4.2.2 a.toNat ha, hrr4.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod]
    exact bxor_eq_u64 _ _
  rw [hv4] at s4
  let r5 := setNat r4 (ns + 1) xab.toNat
  have hrr5 := regsRel_set_scratch hrr4 (by omega : ns ≤ ns + 1) (v := xab.toNat)
  have s5 := reach_bin (st := { st with pc := st.pc + 5, regs := r5 })
    hfn hi5 rfl (by omega) (by omega) (by omega)
  have hv5 : evalBinOp opBand (nthNat r5 (ns + 1) % u64Mod) (nthNat r5 ns % u64Mod) =
      (xab &&& msk).toNat := by
    rw [nthNat_setNat_eq _ _ _ (by simp [r4, r3, r2, r1, setNat_length, hregs.2.1]; omega),
      u64_toNat_mod, nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r3, r2, r1, setNat_length, hregs.2.1]; omega), u64_toNat_mod]
    exact band_eq_u64 _ _
  rw [hv5] at s5
  let r6 := setNat r5 (ns + 1) (xab &&& msk).toNat
  have hrr6 := regsRel_set_scratch hrr5 (by omega : ns ≤ ns + 1) (v := (xab &&& msk).toNat)
  have s6 := reach_bin (st := { st with pc := st.pc + 6, regs := r6 })
    hfn hi6 rfl (by omega) (by omega) (by omega)
  let resU : UInt64 := if AVM.frameGet s.frame c != 0 then AVM.frameGet s.frame a
    else AVM.frameGet s.frame b
  have hv6 : evalBinOp opBxor (nthNat r6 a.toNat % u64Mod) (nthNat r6 (ns + 1) % u64Mod) =
      resU.toNat := by
    rw [hrr6.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by simp [r5, r4, r3, r2, r1, setNat_length, hregs.2.1]; omega),
      u64_toNat_mod]
    have hsel : AVM.frameGet s.frame a ^^^ (xab &&& msk) = resU := by
      apply UInt64.toBitVec_inj.mp
      by_cases hcz : AVM.frameGet s.frame c = 0
      · simp only [resU, msk, isZero, xab, bne, beq_iff_eq.mpr hcz, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        change (AVM.frameGet s.frame a).toBitVec ^^^
          (((AVM.frameGet s.frame a).toBitVec ^^^ (AVM.frameGet s.frame b).toBitVec) &&&
            BitVec.allOnes 64) = (AVM.frameGet s.frame b).toBitVec
        rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      · simp only [resU, msk, isZero, xab, bne, beq_false_of_ne hcz, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]
        change (AVM.frameGet s.frame a).toBitVec ^^^
          (((AVM.frameGet s.frame a).toBitVec ^^^ (AVM.frameGet s.frame b).toBitVec) &&& 0#64) =
          (AVM.frameGet s.frame a).toBitVec
        rw [BitVec.and_zero, BitVec.xor_zero]
    rw [← hsel]; exact bxor_eq_u64 _ _
  rw [hv6] at s6
  exact coreSim_of_slot hmem rfl rfl
    ⟨setNat r6 d.toNat resU.toNat,
     by simpa only [List.length_cons, List.length_nil, Nat.add_assoc] using
       ((((s01.trans s2).trans s3).trans s4).trans s5).trans s6,
     regsRel_set_slot hrr6 hd resU⟩

private theorem coreSim_finish_jnz {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {ci : CoreOp}
    {pre : List Instr0} {r1 : List Nat} {tgt : UInt32} {cond : Bool}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hrr1 : RegsRel fn.numSlots.toNat s.frame r1) (hmem : MemRel st.mem s.mem)
    (htlo : fn.entry.toNat ≤ tgt.toNat) (hthi : tgt.toNat < fn.entry.toNat + fn.codeLen.toNat)
    (htgt_lt : nthNat pcOff (tgt.toNat - fn.entry.toNat) < fn0.code.length)
    (hs0 : LqbReachIn m pre.length st { st with pc := st.pc + pre.length, regs := r1 })
    (hrt0 : nthNat r1 fn.numSlots.toNat % u64Mod = if cond then 1 else 0)
    (hhi : getInstr? fn0.code (st.pc + pre.length) =
      some (mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))))
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s { s with pc := if cond then tgt.toNat else s.pc + 1 }
      st (pre ++ [mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))]) ci := by
  have s1 := reach_jnz_branch (st := { st with pc := st.pc + pre.length, regs := r1 })
    hfn hhi (by omega) htgt_lt
  rw [hrt0] at s1
  cases hbr : cond
  · simp only [hbr, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at s1 ⊢
    exact ⟨r1, st.mem, _, by simpa [List.length_append, Nat.add_assoc] using hs0.trans s1,
      hrr1, hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩
  · simp only [hbr, ↓reduceIte] at s1 ⊢
    exact ⟨r1, st.mem, _, by simpa [Nat.add_assoc] using hs0.trans s1,
      hrr1, hmem, rfl, rfl, .inr ⟨htlo, hthi, rfl⟩⟩

private theorem coreSim_beqz {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {chunk : List Instr0}
    {c : Slot} {tgt : UInt32}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hwf : (decide (c.toNat < fn.numSlots.toNat) && FastInterp.tgtInRange fn tgt) = true)
    (htgt_lt : ∀ t : UInt32, fn.entry.toNat ≤ t.toNat →
      t.toNat < fn.entry.toNat + fn.codeLen.toNat →
      nthNat pcOff (t.toNat - fn.entry.toNat) < fn0.code.length)
    (hl : some [mkConstLo fn.numSlots.toNat 0, mkBin opCeq fn.numSlots.toNat c.toNat
      fn.numSlots.toNat, mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))] =
      some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hexec : AVM.StepResult.next
      { s with pc := if AVM.frameGet s.frame c == 0 then tgt.toNat else s.pc + 1 } = .next s') :
    CoreSimPost m fn pcOff s s' st chunk (.beqz c tgt) := by
  simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨hc, htlo, hthi⟩ := hwf
  cases hl; injection hexec with hexec; subst hexec
  let ns := fn.numSlots.toNat
  obtain ⟨hsl_pre, hsl_post⟩ := lqbSliceAt_drop
    (chunk1 := [mkConstLo ns 0, mkBin opCeq ns c.toNat ns]) hslice
  obtain ⟨s01, hrr2⟩ := reach_ceq_zero hfn hr hregs hc hsl_pre
  have hi2 : getInstr? fn0.code (st.pc + 2) =
      some (mkJnz ns (nthNat pcOff (tgt.toNat - fn.entry.toNat))) := by
    simpa using hsl_post 0 (by simp)
  have hrt0 : nthNat
      (setNat (setNat st.regs ns 0) ns (if AVM.frameGet s.frame c == 0 then 1 else 0))
      ns % u64Mod = if AVM.frameGet s.frame c == 0 then 1 else 0 := by
    rw [nthNat_setNat_eq _ _ _ (by simp [setNat_length, hregs.2.1]; omega)]
    cases (AVM.frameGet s.frame c == 0) <;> decide
  exact coreSim_finish_jnz (pre := [mkConstLo ns 0, mkBin opCeq ns c.toNat ns])
    hfn hr hrr2 hmem htlo hthi (htgt_lt tgt htlo hthi) s01 hrt0 hi2 rfl

private theorem coreSim_br_cmp {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {ci : CoreOp}
    {o : CmpCode} {opC : Nat} {neg : Bool} {a b : Slot} {tgt : UInt32}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hsp : cmpOpNeg? o = some (opC, neg))
    (hwf : ((decide (a.toNat < fn.numSlots.toNat) && decide (b.toNat < fn.numSlots.toNat)) &&
      FastInterp.tgtInRange fn tgt) = true)
    (htgt_lt : ∀ t : UInt32, fn.entry.toNat ≤ t.toNat →
      t.toNat < fn.entry.toNat + fn.codeLen.toNat →
      nthNat pcOff (t.toNat - fn.entry.toNat) < fn0.code.length)
    (hslice : LqbSliceAt fn0.code st.pc
      (emitCmpBin opC neg fn.numSlots.toNat a.toNat b.toNat fn.numSlots.toNat
        (fn.numSlots.toNat + 1) ++
          [mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))]))
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s
      { s with pc := if evalCmpBool o 0 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
          then tgt.toNat else s.pc + 1 }
      st (emitCmpBin opC neg fn.numSlots.toNat a.toNat b.toNat fn.numSlots.toNat
        (fn.numSlots.toNat + 1) ++
          [mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))]) ci := by
  simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨ha, hb⟩, htlo, hthi⟩ := hwf
  obtain ⟨hop, cond, hev, hcmp⟩ :=
    cmpOpNeg_eval hsp (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
  let ns := fn.numSlots.toNat
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have hev' : evalBinOp opC (nthNat st.regs a.toNat % u64Mod) (nthNat st.regs b.toNat % u64Mod) =
      if cond then 1 else 0 := by
    rw [hregs.2.2 a.toNat ha, hregs.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod]; exact hev
  obtain ⟨r1, s0, hr1len, hr1t0, hr1oth⟩ :=
    reach_cmp64_family (neg := neg) hfn hop (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by rw [hregs.2.1, hr]) hev' hsl1
  have hrr1 : RegsRel ns s.frame r1 :=
    ⟨hregs.1, by omega, fun i hi => by
      rw [hr1oth i (by omega) (by omega) (by omega)]; exact hregs.2.2 i hi⟩
  have hi1 : getInstr? fn0.code (st.pc +
      (emitCmpBin opC neg ns a.toNat b.toNat ns (ns + 1)).length) =
      some (mkJnz ns (nthNat pcOff (tgt.toNat - fn.entry.toNat))) := by
    simpa using hsl2 0 (by simp)
  have hbeq : (if neg then !cond else cond) =
      evalCmpBool o 0 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) := by
    unfold evalCmp at hcmp
    cases h1 : (if neg then !cond else cond) <;>
      cases h2 : evalCmpBool o 0 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) <;>
      first | rfl | (simp [h1, h2] at hcmp)
  have hrt0 : nthNat r1 ns % u64Mod =
      if evalCmpBool o 0 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) then 1 else 0 := by
    rw [hr1t0, hbeq]
    cases evalCmpBool o 0 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) <;> decide
  exact coreSim_finish_jnz hfn hr hrr1 hmem htlo hthi (htgt_lt tgt htlo hthi) s0 hrt0 hi1 hnt

private theorem coreSim_load {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {op bytes : Nat} {d b : Slot} {disp mask v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .load) (hbw : memOpWidth op = bytes)
    (hbw_pos : 1 ≤ bytes) (hbw_le : bytes ≤ 8) (hmask : mask.toNat = 256 ^ bytes - 1)
    (hwf : (decide (d.toNat < fn.numSlots.toNat) && decide (b.toNat < fn.numSlots.toNat)) = true)
    (hl : some (emitLoadDisp op d.toNat b.toNat fn.numSlots.toNat disp) = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hld : AVM.memLoad s.mem bytes false (AVM.frameGet s.frame b + disp) mask = some v)
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }
      st chunk ci := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; cases hl
  obtain ⟨lr', hreach, hlrlen, hdst, hoth⟩ :=
    reach_load_disp hfn hop hbw hbw_pos hbw_le hmask hslice (by omega) (by omega)
      (by omega) (by omega) (by rw [hregs.2.1, hr]) hmem (hregs.2.2 b.toNat hwf.2) hld
  exact coreSim_of_slot hmem rfl hnt
    ⟨lr', hreach, regsRel_of_slot_eq hregs (by omega) hdst (fun i hi hne => hoth i hne (by omega))⟩

private theorem coreSim_store {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {chunk : List Instr0} {ci : CoreOp}
    {op bytes : Nat} {v b : Slot} {disp : UInt64} {m' : Mem 64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs) (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .store) (hbw : memOpWidth op = bytes)
    (hbw_pos : 1 ≤ bytes) (hbw_le : bytes ≤ 8)
    (hwf : (decide (v.toNat < fn.numSlots.toNat) && decide (b.toNat < fn.numSlots.toNat)) = true)
    (hl : some (emitStoreDisp op v.toNat b.toNat fn.numSlots.toNat disp) = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hst : AVM.memStore s.mem bytes (AVM.frameGet s.frame b + disp)
      (AVM.frameGet s.frame v) = some m')
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s { s with pc := s.pc + 1, mem := m' } st chunk ci := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; cases hl
  obtain ⟨lr', hreach, hlrlen, hmem', hoth⟩ :=
    reach_store_disp hfn hop hbw hbw_pos hbw_le hslice (by omega) (by omega)
      (by omega) (by omega) (by omega) (by rw [hregs.2.1, hr]) hmem
      (hregs.2.2 v.toNat hwf.1) (hregs.2.2 b.toNat hwf.2) hst
  exact ⟨lr', _, _, hreach,
    ⟨hregs.1, by omega, fun i hi => by rw [hoth i (by omega)]; exact hregs.2.2 i hi⟩,
    hmem', rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem reach_preOpt_cmpTail {m : FlatMod0} {fn0 : FlatFn0} {st : ExecState}
    {ns opC ra rb : Nat} {neg : Bool} {o : CmpCode} {d : Slot}
    {pre : List Instr0} {r1 : List Nat} {frame : List UInt64} {va vb res : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = ns + 3)
    (hrr1 : RegsRel ns frame r1) (hd : d.toNat < ns) (hra : ra < fn0.numRegs)
    (hrb : rb < fn0.numRegs)
    (hpre : LqbReachIn m pre.length st { st with pc := st.pc + pre.length, regs := r1 })
    (hsp : cmpOpNeg? o = some (opC, neg))
    (hva : nthNat r1 ra = va.toNat) (hvb : nthNat r1 rb = vb.toNat)
    (hres : evalCmp o 0 va vb = res)
    (hslice : LqbSliceAt fn0.code (st.pc + pre.length)
      (emitCmpBin opC neg d.toNat ra rb ns (ns + 1))) :
    ∃ lr',
      LqbReachIn m (pre ++ emitCmpBin opC neg d.toNat ra rb ns (ns + 1)).length st
        { st with pc := st.pc + (pre ++ emitCmpBin opC neg d.toNat ra rb ns (ns + 1)).length,
                  regs := lr' } ∧
      RegsRel ns (AVM.frameSet frame d res) lr' := by
  obtain ⟨hopC, cond, hev0, hcmpEq⟩ := cmpOpNeg_eval hsp va vb
  have hev : evalBinOp opC (nthNat r1 ra % u64Mod) (nthNat r1 rb % u64Mod) =
      if cond then 1 else 0 := by rw [hva, hvb, u64_toNat_mod, u64_toNat_mod]; exact hev0
  obtain ⟨r2, hr2, hr2len, hr2d, hr2oth⟩ :=
    reach_cmp64_family (st := { st with pc := st.pc + pre.length, regs := r1 })
      (neg := neg) (d := d.toNat) (ra := ra) (rb := rb) (t0 := ns) (t1 := ns + 1)
      hfn hopC (by omega) hra hrb (by omega) (by omega) (by omega) (by rw [hrr1.2.1, hr]) hev hslice
  rw [hcmpEq, hres] at hr2d
  exact ⟨r2, by simpa [List.length_append, Nat.add_assoc] using hpre.trans hr2,
    regsRel_of_slot_eq hrr1 (by omega) hr2d fun i hi hne => by
      rw [hr2oth i hne (by omega) (by omega), hrr1.2.2 i hi]⟩

/-- Forward simulation for `QbeToRB64.Emit`'s 3 pre-`OptPasses` direct `OptOp`s (`cmp` at `.w64`,
`cmpi`, `subi`). -/
public theorem lowerPreOpt_sim {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {s s' : AVM.State} {st : ExecState} {oi : OptOp} {chunk : List Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn0) (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hwf : oi.wf fn = true) (hl : lowerPreOpt fn.numSlots.toNat oi = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hexec : execOpt oi s = .next s') :
    ∃ lr',
      LqbReachIn m chunk.length st { st with pc := st.pc + chunk.length, regs := lr' } ∧
      RegsRel fn.numSlots.toNat s'.frame lr' ∧
      s'.pc = s.pc + 1 ∧ s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  cases oi with
  | subi d a imm =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execOpt] at hexec; injection hexec with hexec; subst hexec
    injection hl with hl; subst hl
    obtain ⟨lr', hreach, hrr⟩ :=
      reach_const64_binop (op := opSub) hfn hr hregs rfl hwf.1 hwf.2 hslice (sub64_eq_u64 _ _)
    exact ⟨lr', hreach, hrr, rfl, rfl, rfl, rfl⟩
  | cmp o d a b w =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨hd, ha⟩, hb⟩, _⟩ := hwf
    dsimp only [execOpt] at hexec; injection hexec with hexec; subst hexec
    dsimp only [lowerPreOpt] at hl
    by_cases hsh : (w.shift == 0) = true
    · simp only [hsh, ↓reduceIte] at hl
      cases hsp : cmpOpNeg? o with
      | none => rw [hsp] at hl; cases hl
      | some sp =>
        rcases sp with ⟨opC, neg⟩; rw [hsp] at hl; injection hl with hl; subst hl
        obtain ⟨lr', hreach, hrr⟩ := reach_preOpt_cmpTail
          (res := evalCmp o w.shift (AVM.frameGet s.frame a) (AVM.frameGet s.frame b))
          (pre := []) hfn hr hregs hd (by omega) (by omega) (LqbReachIn.refl st) hsp
          (hregs.2.2 a.toNat ha) (hregs.2.2 b.toNat hb) (by rw [beq_iff_eq.mp hsh]; rfl)
          (by simpa using hslice)
        exact ⟨lr', by simpa using hreach, hrr, rfl, rfl, rfl, rfl⟩
    · simp [hsh] at hl
  | cmpi o d a imm w =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨hd, ha⟩, _⟩ := hwf
    dsimp only [execOpt] at hexec; injection hexec with hexec; subst hexec
    dsimp only [lowerPreOpt] at hl
    cases hsp : cmpOpNeg? o with
    | none => rw [hsp] at hl; cases hl
    | some sp =>
      rcases sp with ⟨opC, neg⟩; rw [hsp] at hl; dsimp only at hl
      by_cases ho6 : o.toNat < 6
      · simp only [ho6, ↓reduceIte, Option.some.injEq] at hl; subst hl
        obtain ⟨hsl_c, hsl_b⟩ := lqbSliceAt_drop hslice
        have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl_c (by omega) hrlen
        have hrr1 := regsRel_set_scratch hregs (Nat.le_refl ns) (v := imm.toNat)
        have hlt6_eq : evalCmp o 0 (AVM.frameGet s.frame a) imm =
            evalCmp o w.shift (AVM.frameGet s.frame a) imm := by
          have ho4 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 5 := by
            unfold cmpOpNeg? at hsp
            split at hsp <;> first | (cases hsp; done) | (exfalso; exact absurd ho6 (by decide)) |
              decide
          rcases ho4 with rfl | rfl | rfl | rfl <;> simp [evalCmp, evalCmpBool]
        obtain ⟨r2, hr2, hrr2⟩ := reach_preOpt_cmpTail hfn hr hrr1 hd (by omega) (by omega) hr1 hsp
          (hrr1.2.2 a.toNat ha) (nthNat_setNat_eq _ _ _ (by omega)) hlt6_eq hsl_b
        exact ⟨r2, hr2, hrr2, rfl, rfl, rfl, rfl⟩
      · simp only [ho6, ↓reduceIte, Option.some.injEq] at hl; subst hl
        let simm : UInt64 := (sext64 w.shift imm).toUInt64
        obtain ⟨hsl_pre, hsl_t⟩ := lqbSliceAt_drop hslice
        obtain ⟨hsl_a, hsl_imm⟩ := lqbSliceAt_drop hsl_pre
        obtain ⟨r1, hr1, hr1len, hr1t0, hr1oth⟩ := reach_emitSext hfn hsl_a
          (by omega) (by omega) (by omega) (by omega) (by omega) (by cases w <;> decide)
          hrlen (AVM.frameGet s.frame a) (hregs.2.2 a.toNat ha)
        rw [UInt8.ofNat_toNat] at hr1t0
        let pA := (emitSext ns a.toNat (ns + 2) w.shift.toNat).length
        have hr2 := reach_emitConst64 (st := { st with pc := st.pc + pA, regs := r1 })
          (dst := ns + 1) (v := simm) hfn hsl_imm (by omega) hr1len
        let r2 := setNat r1 (ns + 1) simm.toNat
        have hrr2 : RegsRel ns s.frame r2 := ⟨hregs.1, by rw [setNat_length, hr1len]; omega,
          fun i hi => by
            rw [nthNat_setNat_ne _ _ _ _ (by omega), hr1oth i (by omega) (by omega)]
            exact hregs.2.2 i hi⟩
        have hsext_eq : evalCmp o 0 (sext64 w.shift (AVM.frameGet s.frame a)).toUInt64 simm =
            evalCmp o w.shift (AVM.frameGet s.frame a) imm := by
          have h1 : ∀ x : UInt64, sext64 0 (sext64 w.shift x).toUInt64 = sext64 w.shift x :=
            fun x => by simp [sext64]
          have ho2 : o = 6 ∨ o = 9 := by
            unfold cmpOpNeg? at hsp
            split at hsp <;> first | (cases hsp; done) | (exfalso; apply ho6; decide) | decide
          rcases ho2 with rfl | rfl <;> simp [evalCmp, evalCmpBool, simm, h1]
        obtain ⟨r3, hr3, hrr3⟩ := reach_preOpt_cmpTail
          (pre := emitSext ns a.toNat (ns + 2) w.shift.toNat ++ emitConst64 (ns + 1) simm)
          hfn hr hrr2 hd (by omega) (by omega)
          (by simpa [pA, List.length_append, Nat.add_assoc] using hr1.trans hr2) hsp
          (by rw [nthNat_setNat_ne _ _ _ _ (by omega), hr1t0])
          (nthNat_setNat_eq _ _ _ (by omega)) hsext_eq hsl_t
        exact ⟨r3, hr3, hrr3, rfl, rfl, rfl, rfl⟩
  | _ => cases hl

/-- Forward simulation for every lowered non-call/non-return `CoreOp` (`0` split bombs). -/
public theorem lowerCoreOp_noncall_sim {P : RB64.Prog} {entryIdx : Nat} {m : FlatMod0}
    {fn : RB64.FnInfo} {fn0 : FlatFn0} {pcOff : List Nat}
    {s s' : AVM.State} {st : ExecState} {ci : CoreOp} {chunk : List Instr0}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hwf : ci.wf P.fns fn = true)
    (hl : lowerCoreOp P.fns (swapPerm entryIdx) (fun t => nthNat pcOff (t.toNat - fn.entry.toNat))
      fn.numSlots.toNat fn.retCount.toNat ci = some chunk)
    (hslice : LqbSliceAt fn0.code st.pc chunk)
    (htgt_lt : ∀ t : UInt32, fn.entry.toNat ≤ t.toNat →
      t.toNat < fn.entry.toNat + fn.codeLen.toNat →
      nthNat pcOff (t.toNat - fn.entry.toNat) < fn0.code.length)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hnocall : match ci with | .bcall _ _ _ | .bret _ => False | _ => True)
    (hexec : execCore P.fns ci s P.callTables
      (P.evalSp s.pc (s.stk.map (·.pc))) P.roBase = .next s') :
    CoreSimPost m fn pcOff s s' st chunk ci := by
  let ns := fn.numSlots.toNat
  let mapTgt (t : UInt32) : Nat := nthNat pcOff (t.toNat - fn.entry.toNat)
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  cases ci with
  | add _ _ _ =>
    exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by simp [evalBinOp, UInt64.toNat_add, u64Mod])
  | sub _ _ _ => exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl (sub64_eq_u64 _ _)
  | mul _ _ _ =>
    exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by simp [evalBinOp, UInt64.toNat_mul, u64Mod])
  | and _ _ _ => exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl (band_eq_u64 _ _)
  | or _ _ _ => exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl (bor_eq_u64 _ _)
  | xor _ _ _ => exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl (bxor_eq_u64 _ _)
  | sll _ _ _ => exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl (shl_eq_u64 _ _)
  | srl _ _ _ => exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl (lshr_eq_u64 _ _)
  | sra _ _ _ =>
    exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl (ashr64_eq_evalSra64 _ _)
  | addzw _ _ _ =>
    exact coreSim_rrZw hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by simp [evalBinOp, UInt64.toNat_add, u64Mod])
  | subzw _ _ _ =>
    exact coreSim_rrZw hfn hr hregs hmem rfl hwf hl hslice hexec rfl (sub64_eq_u64 _ _)
  | mulzw _ _ _ =>
    exact coreSim_rrZw hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by simp [evalBinOp, UInt64.toNat_mul, u64Mod])
  | sllzw _ a b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
    have h31 := u64_and31_lt32 (AVM.frameGet s.frame b)
    obtain ⟨lr1, hpre, hrr1⟩ := reach_shift32_var (op := opShl)
      (v := AVM.frameGet s.frame a <<< (AVM.frameGet s.frame b &&& 31))
      hfn hr hregs rfl hwf.1.1 hwf.1.2 hwf.2 hsl1
      (by unfold evalBinOp; change (_ <<< (_ % 64)) % u64Mod = _
          simp only [UInt64.toNat_shiftLeft,
            Nat.mod_eq_of_lt (by omega : (AVM.frameGet s.frame b &&& 31).toNat < 64)])
    exact coreSim_of_slot hmem hexec.symm rfl (reach_append_mask32 hfn hr hwf.1.1 hsl2 hpre hrr1)
  | srlzw _ _ b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    have := u64_and31_lt32 (AVM.frameGet s.frame b)
    exact coreSim_of_slot hmem hexec.symm rfl
      (reach_shift32_var (op := opLshr) hfn hr hregs rfl hwf.1.1 hwf.1.2 hwf.2 hslice
        (by unfold evalBinOp; change (_ % u64Mod) >>> (_ % 64) = _
            rw [u64_toNat_mod, Nat.mod_eq_of_lt (by omega), UInt64.toNat_shiftRight,
              Nat.mod_eq_of_lt (by omega)]))
  | srazw _ _ _ => exact coreSim_srazw hfn hr hregs hmem hwf hl hslice hexec
  | addi _ _ _ =>
    exact coreSim_imm64 hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by simp [evalBinOp, UInt64.toNat_add, u64Mod])
  | andi _ _ _ =>
    exact coreSim_imm64 hfn hr hregs hmem rfl hwf hl hslice hexec rfl (band_eq_u64 _ _)
  | ori _ _ _ => exact coreSim_imm64 hfn hr hregs hmem rfl hwf hl hslice hexec rfl (bor_eq_u64 _ _)
  | xori _ _ _ =>
    exact coreSim_imm64 hfn hr hregs hmem rfl hwf hl hslice hexec rfl (bxor_eq_u64 _ _)
  | addizw _ a imm =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
    obtain ⟨lr1, hpre, hrr1⟩ :=
      reach_const64_binop (op := opAdd) (v := AVM.frameGet s.frame a + imm)
        hfn hr hregs rfl hwf.1 hwf.2 hsl1 (by simp [evalBinOp, UInt64.toNat_add, u64Mod])
    exact coreSim_of_slot hmem hexec.symm rfl (reach_append_mask32 hfn hr hwf.1 hsl2 hpre hrr1)
  | sllizw _ a amt =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
    obtain ⟨lr1, hpre, hrr1⟩ := reach_constLo_bin_rhs (op := opShl) (imm := amt.toNat % 32)
      (v := AVM.frameGet s.frame a <<< (amt &&& 31).toUInt64)
      hfn hr hregs rfl hwf.1.1 hwf.1.2 (by unfold u32Mod; omega) hsl1
      (by simp only [evalBinOp, UInt64.toNat_shiftLeft, u8_and31_toUInt64_toNat amt,
            Nat.mod_eq_of_lt (by omega : amt.toNat % 32 < 64)]; rfl)
    exact coreSim_of_slot hmem hexec.symm rfl (reach_append_mask32 hfn hr hwf.1.1 hsl2 hpre hrr1)
  | sraiw _ _ _ => exact coreSim_sraiw hfn hr hregs hmem hwf hl hslice hexec
  | slli _ _ amt =>
    exact coreSim_shImm64 hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by simp only [evalBinOp, UInt64.toNat_shiftLeft, u8_and63_toUInt64_toNat amt,
            Nat.mod_eq_of_lt (by omega : amt.toNat % 64 < 64)]; rfl)
  | srli _ a amt =>
    exact coreSim_shImm64 hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by unfold evalBinOp
          change ((AVM.frameGet s.frame a).toNat % u64Mod) >>> ((amt.toNat % 64) % 64) = _
          rw [u64_toNat_mod, Nat.mod_mod, UInt64.toNat_shiftRight,
            u8_and63_toUInt64_toNat amt, Nat.mod_mod])
  | srai _ _ amt =>
    exact coreSim_shImm64 hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by have h63 := u8_and63_toUInt64_toNat amt
          have h63_and : ((amt &&& 63).toUInt64 &&& 63) = (amt &&& 63).toUInt64 := by
            apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and, h63]
            change (amt.toNat % 64) &&& (2 ^ 6 - 1) = amt.toNat % 64
            rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
          rw [← h63]; change ashr64 _ _ = _
          rw [ashr64_eq_evalSra64, evalSra64, evalSrai64, h63_and])
  | mov d a =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    have hi0 : getInstr? fn0.code st.pc = some (mkMov d.toNat a.toNat) := by
      simpa using hslice 0 (by simp)
    have s1 := reach_mov hfn hi0 (by omega) (by omega)
    rw [hregs.2.2 a.toNat hwf.2, u64_toNat_mod] at s1
    exact coreSim_of_slot hmem hexec.symm rfl ⟨_, s1, regsRel_set_slot hregs hwf.1 _⟩
  | movi d imm =>
    dsimp only [CoreOp.wf] at hwf; simp only [decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    exact coreSim_of_slot hmem hexec.symm rfl
      ⟨_, reach_emitConst64 (dst := d.toNat) (v := imm) hfn hslice (by omega) hrlen,
       regsRel_set_slot hregs hwf imm⟩
  | neg _ _ =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    exact coreSim_of_slot hmem hexec.symm rfl
      (reach_constLo_bin_lhs (op := opSub) (imm := 0) hfn hr hregs rfl hwf.1 hwf.2 (by decide)
        hslice (sub64_eq_u64 0 _))
  | not d a =>
    have hff : [mkConstLo ns 0xFFFFFFFF, mkConstHi ns 0xFFFFFFFF, mkBin opBxor d.toNat a.toNat ns] =
        emitConst64 ns RB64.mask64 ++ [mkBin opBxor d.toNat a.toNat ns] := by
      simp [emitConst64, RB64.mask64, u32Mod]
    have hcomp : AVM.frameGet s.frame a ^^^ RB64.mask64 = ~~~ AVM.frameGet s.frame a :=
      UInt64.toBitVec_inj.mp BitVec.xor_allOnes
    exact coreSim_imm64 hfn hr hregs hmem rfl hwf (by dsimp only [lowerCoreOp] at hl; rwa [← hff])
      hslice hexec rfl (by rw [bxor_eq_u64, hcomp])
  | sextb _ _ => exact coreSim_sext (sh := 56) hfn hr hregs hmem (by decide) hwf hl hslice hexec rfl
  | sexth _ _ => exact coreSim_sext (sh := 48) hfn hr hregs hmem (by decide) hwf hl hslice hexec rfl
  | sextw _ _ => exact coreSim_sext (sh := 32) hfn hr hregs hmem (by decide) hwf hl hslice hexec rfl
  | zextw _ _ =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; cases hl
    exact coreSim_of_slot hmem hexec.symm rfl
      (reach_constLo_bin_rhs (op := opBand) (imm := 0xFFFFFFFF)
        hfn hr hregs rfl hwf.1 hwf.2 (by decide) hslice (band_eq_u64 _ mask32))
  | udivt _ _ _ =>
    exact coreSim_divTrap hfn hr hregs hmem rfl hwf hl hslice hexec rfl fun hne =>
      by simp only [evalBinOp, u64_ne_zero_beq_false hne, Bool.false_eq_true, ↓reduceIte,
           ← UInt64.toNat_div]
  | uremt _ _ _ =>
    exact coreSim_divTrap hfn hr hregs hmem rfl hwf hl hslice hexec rfl fun hne =>
      by simp only [evalBinOp, u64_ne_zero_beq_false hne, Bool.false_eq_true, ↓reduceIte,
           ← UInt64.toNat_mod]
  | udivz _ _ b =>
    exact coreSim_rr hfn hr hregs hmem rfl hwf hl hslice hexec rfl
      (by by_cases h0 : AVM.frameGet s.frame b = 0
          · simp [evalBinOp, h0]
          · simp only [evalBinOp, beq_false_of_ne h0, u64_ne_zero_beq_false h0, Bool.false_eq_true,
              ↓reduceIte, ← UInt64.toNat_div])
  | lbu _ _ _ | lwu _ _ _ | ld _ _ _ =>
    dsimp only [execCore] at hexec
    cases hld : AVM.memLoad s.mem _ _ _ _ with
    | none => rw [hld] at hexec; cases hexec
    | some _ =>
      rw [hld] at hexec; injection hexec with hexec; subst hexec
      exact coreSim_load hfn hr hregs hmem rfl rfl (by decide) (by decide) (by decide)
        hwf hl hslice hld rfl
  | sb _ _ _ | sw _ _ _ | sd _ _ _ =>
    dsimp only [execCore] at hexec
    cases hst : AVM.memStore s.mem _ _ _ with
    | none => rw [hst] at hexec; cases hexec
    | some _ =>
      rw [hst] at hexec; injection hexec with hexec; subst hexec
      exact coreSim_store hfn hr hregs hmem rfl rfl (by decide) (by decide) hwf hl hslice hst rfl
  | jmp tgt =>
    dsimp only [CoreOp.wf] at hwf
    simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; subst hexec; cases hl
    have hi0 : getInstr? fn0.code st.pc = some (mkJmp (mapTgt tgt)) := by
      simpa using hslice 0 (by simp)
    have hlt := htgt_lt tgt hwf.1 hwf.2
    have s1 : stepMod0 m st = .cont { st with pc := mapTgt tgt } := by
      rw [step_single_instr hfn hi0]
      simp [stepInstr, mkJmp, mkInstr0, show opKind opJmp = .jmp from rfl,
        Nat.ble_eq.mpr (show mapTgt tgt + 1 ≤ fn0.code.length by dsimp [mapTgt]; omega)]
    exact ⟨st.regs, st.mem, mapTgt tgt, LqbReachIn.single s1, hregs, hmem,
      rfl, rfl, .inr ⟨hwf.1, hwf.2, rfl⟩⟩
  | bnez c tgt =>
    dsimp only [CoreOp.wf] at hwf
    simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hc, htlo, hthi⟩ := hwf
    dsimp only [execCore] at hexec; injection hexec with hexec; subst hexec; cases hl
    have hi0 : getInstr? fn0.code st.pc = some (mkJnz c.toNat (mapTgt tgt)) := by
      simpa using hslice 0 (by simp)
    have s1 := reach_jnz_branch hfn hi0 (by omega) (htgt_lt tgt htlo hthi)
    rw [hregs.2.2 c.toNat hc, u64_toNat_mod] at s1
    by_cases hcz : AVM.frameGet s.frame c = 0
    · have hcz' : s.frame.getD c.toNat 0 = 0 := hcz
      simp only [hcz', UInt64.toNat_zero, Nat.beq_eq, ↓reduceIte] at s1
      exact ⟨st.regs, st.mem, st.pc + 1, s1, hregs, hmem, rfl, rfl,
        .inl ⟨by simp [hcz], rfl, rfl⟩⟩
    · have hbf : Nat.beq (s.frame.getD c.toNat 0).toNat 0 = false := u64_ne_zero_beq_false hcz
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at s1
      exact ⟨st.regs, st.mem, mapTgt tgt, s1, hregs, hmem, rfl, rfl,
        .inr ⟨by simp [hcz, htlo], by simp [hcz, hthi], by simp [hcz, mapTgt]⟩⟩
  | beqz _ _ => exact coreSim_beqz hfn hr hregs hmem hwf htgt_lt hl hslice hexec
  | beq _ _ _ =>
    injection hexec with hexec; subst hexec; cases hl
    exact coreSim_br_cmp (o := 0) hfn hr hregs hmem rfl hwf htgt_lt hslice rfl
  | bne _ _ _ =>
    injection hexec with hexec; subst hexec; cases hl
    exact coreSim_br_cmp (o := 1) hfn hr hregs hmem rfl hwf htgt_lt hslice rfl
  | bltu _ _ _ =>
    injection hexec with hexec; subst hexec; cases hl
    exact coreSim_br_cmp (o := 2) hfn hr hregs hmem rfl hwf htgt_lt hslice rfl
  | bgeu _ _ _ =>
    injection hexec with hexec; subst hexec; cases hl
    exact coreSim_br_cmp (o := 5) hfn hr hregs hmem rfl hwf htgt_lt hslice rfl
  | select _ _ _ _ => exact coreSim_select hfn hr hregs hmem hwf hl hslice hexec
  | _ => first | exact False.elim hnocall | (cases hl; done) | (cases hexec; done)

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
