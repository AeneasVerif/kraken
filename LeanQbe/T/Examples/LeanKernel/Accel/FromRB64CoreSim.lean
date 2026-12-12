/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Base
public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Lemmas

/-!
# `CoreOp` Single-Step Simulation for `Accel/FromRB64` (`FromRB64CoreSim`)

Forward simulation for every non-call/non-return `CoreOp` instruction lowered into `LQB0`
bytecode. Each instruction family is factored into a small helper (`<= 250` LOC) dispatched by
`lowerCoreOp_noncall_sim`.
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
  ∃ k lr' mem' pc',
    LqbReachIn m k st { st with pc := pc', regs := lr', mem := mem' } ∧
    RegsRel fn.numSlots.toNat s'.frame lr' ∧
    MemRel mem' s'.mem ∧
    s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
    ((s'.pc = s.pc + 1 ∧ pc' = st.pc + chunk.length ∧
        Instr.isTerminator (.core ci) = false) ∨
     (fn.entry.toNat ≤ s'.pc ∧ s'.pc < fn.entry.toNat + fn.codeLen.toNat ∧
      pc' = nthNat pcOff (s'.pc - fn.entry.toNat)))

private theorem mask32_land_u64 (v : UInt64) :
    Nat.land v.toNat 0xFFFFFFFF % u64Mod = (v &&& mask32).toNat := by
  rw [UInt64.toNat_and]
  have hlt : Nat.land v.toNat 0xFFFFFFFF < u64Mod := by
    change (v.toNat &&& (2 ^ 32 - 1)) < 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt hlt]; rfl

private theorem u64_ne_zero_beq_false {x : UInt64} (h : x ≠ 0) :
    Nat.beq x.toNat 0 = false :=
  Bool.eq_false_iff.mpr fun ht => h (UInt64.toNat_inj.mp (Nat.beq_eq.mp ht))

private theorem u64_ne_beq_false {x y : UInt64} (h : x ≠ y) :
    Nat.beq x.toNat y.toNat = false :=
  Bool.eq_false_iff.mpr fun ht => h (UInt64.toNat_inj.mp (Nat.beq_eq.mp ht))

private theorem u64_lt_ble_true {x y : UInt64} (h : x < y) :
    Nat.ble (x.toNat + 1) y.toNat = true := by
  have hlt : x.toNat < y.toNat := h
  exact Nat.ble_eq.mpr (by omega)

private theorem u64_not_lt_ble_false {x y : UInt64} (h : ¬ (x < y)) :
    Nat.ble (x.toNat + 1) y.toNat = false := by
  have hge : ¬ (x.toNat < y.toNat) := h
  exact Bool.eq_false_iff.mpr fun ht => by have := Nat.ble_eq.mp ht; omega

private theorem u64_and31_lt32 (x : UInt64) : (x &&& 31).toNat < 32 := by
  rw [UInt64.toNat_and]
  change x.toNat &&& (2 ^ 5 - 1) < 32
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem u8_and31_toUInt64_toNat (amt : UInt8) :
    (amt &&& 31).toUInt64.toNat = amt.toNat % 32 := by
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and]
  change amt.toNat &&& (2 ^ 5 - 1) = amt.toNat % 32
  exact Nat.and_two_pow_sub_one_eq_mod amt.toNat 5

private theorem u8_and63_toUInt64_toNat (amt : UInt8) :
    (amt &&& 63).toUInt64.toNat = amt.toNat % 64 := by
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and]
  change amt.toNat &&& (2 ^ 6 - 1) = amt.toNat % 64
  exact Nat.and_two_pow_sub_one_eq_mod amt.toNat 6

private theorem coreSim_bin1 {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {ci : CoreOp}
    {op : Nat} {d a b : Slot} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc [mkBin op d.toNat a.toNat b.toNat])
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (AVM.frameGet s.frame b).toNat = v.toNat)
    (hs' : s' = { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v })
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s s' st [mkBin op d.toNat a.toNat b.toNat] ci := by
  subst hs'
  have hi0 : getInstr? fn0.code st.pc = some (mkBin op d.toNat a.toNat b.toNat) := by
    simpa using hslice 0 (by simp)
  have hr1 := reach_bin hfn hi0 hop (by omega) (by omega) (by omega)
  simp only [AVM.frameGet] at hev
  rw [hregs.2.2 a.toNat ha, hregs.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod, hev] at hr1
  exact ⟨1, _, st.mem, st.pc + 1, hr1, regsRel_set_slot hregs hd v, hmem,
    rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem coreSim_binZw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {ci : CoreOp}
    {op : Nat} {d a b : Slot} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      (mkBin op d.toNat a.toNat b.toNat :: emitMask32 d.toNat fn.numSlots.toNat))
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (AVM.frameGet s.frame b).toNat = v.toNat)
    (hs' : s' = { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d (v &&& mask32) })
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s s' st
      (mkBin op d.toNat a.toNat b.toNat :: emitMask32 d.toNat fn.numSlots.toNat) ci := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  subst hs'
  have hi0 : getInstr? fn0.code st.pc = some (mkBin op d.toNat a.toNat b.toNat) := by
    simpa using hslice 0 (by simp [emitMask32])
  have hr1 := reach_bin hfn hi0 hop (by omega) (by omega) (by omega)
  simp only [AVM.frameGet] at hev
  rw [hregs.2.2 a.toNat ha, hregs.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod, hev] at hr1
  let r1 := setNat st.regs d.toNat v.toNat
  have hsl2 : LqbSliceAt fn0.code (st.pc + 1) (emitMask32 d.toNat ns) := fun k hk => by
    have := hslice (1 + k) (by simp [emitMask32] at hk ⊢; omega)
    simpa [Nat.add_comm 1 k, Nat.add_assoc] using this
  have hr2 := reach_emitMask32 (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hsl2 (by omega) (by omega) (by omega) (by rw [setNat_length]; exact hrlen)
  have hmk : Nat.land (nthNat r1 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod = (v &&& mask32).toNat := by
    rw [nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
    exact mask32_land_u64 v
  rw [hmk] at hr2
  have hreach : LqbReachIn m 3 st
      { st with
        pc := st.pc + 3
        regs := setNat (setNat r1 ns 0xFFFFFFFF) d.toNat (v &&& mask32).toNat } := by
    simpa [Nat.add_assoc] using hr1.trans hr2
  have hrr := regsRel_set_slot
    (regsRel_set_scratch (regsRel_set_slot hregs hd v) (Nat.le_refl ns) (v := 0xFFFFFFFF))
    hd (v &&& mask32)
  simp only [AVM.frameSet, List.set_set] at hrr
  exact ⟨3, _, st.mem, st.pc + 3, hreach, hrr, hmem, rfl, rfl,
    .inl ⟨rfl, by simp [emitMask32], hnt⟩⟩

private theorem coreSim_binImm {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {ci : CoreOp}
    {op : Nat} {d a : Slot} {imm v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      (emitConst64 fn.numSlots.toNat imm ++ [mkBin op d.toNat a.toNat fn.numSlots.toNat]))
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat imm.toNat = v.toNat)
    (hs' : s' = { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v })
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s s' st
      (emitConst64 fn.numSlots.toNat imm ++ [mkBin op d.toNat a.toNat fn.numSlots.toNat]) ci := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  subst hs'
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl1 (by omega) hrlen
  let r1 := setNat st.regs ns imm.toNat
  have hi1 : getInstr? fn0.code (st.pc + (emitConst64 ns imm).length) =
      some (mkBin op d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
  have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
    hfn hi1 hop (by omega) (by omega) (by omega)
  have hev' : evalBinOp op (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) = v.toNat := by
    simp only [AVM.frameGet] at hev
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod, hev]
  rw [hev'] at hr2
  exact ⟨_, _, st.mem, _, by simpa [List.length_append, Nat.add_assoc] using hr1.trans hr2,
    regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl _) (v := imm.toNat)) hd v,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem coreSim_sllzw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a b : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      ([mkConstLo fn.numSlots.toNat 31, mkBin opBand fn.numSlots.toNat b.toNat fn.numSlots.toNat,
        mkBin opShl d.toNat a.toNat fn.numSlots.toNat] ++ emitMask32 d.toNat fn.numSlots.toNat)) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          ((AVM.frameGet s.frame a <<< (AVM.frameGet s.frame b &&& 31)) &&& mask32) }
      st ([mkConstLo fn.numSlots.toNat 31, mkBin opBand fn.numSlots.toNat b.toNat fn.numSlots.toNat,
        mkBin opShl d.toNat a.toNat fn.numSlots.toNat] ++ emitMask32 d.toNat fn.numSlots.toNat)
      (.sllzw d a b) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 31) := by simpa using hsl1 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opBand ns b.toNat ns) := by
    simpa using hsl1 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkBin opShl d.toNat a.toNat ns) := by
    simpa using hsl1 2 (by simp)
  have s1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 31 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns 31
  have s2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl ht0 (by omega) ht0
  have hsh : evalBinOp opBand (nthNat r1 b.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      (AVM.frameGet s.frame b &&& 31).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 b.toNat hb, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    have : (31 : Nat) % u64Mod = (31 : UInt64).toNat := by decide
    rw [this]; unfold evalBinOp
    change ((AVM.frameGet s.frame b).toNat &&& (31 : UInt64).toNat) % u64Mod = _
    rw [← UInt64.toNat_and, u64_toNat_mod]
  rw [hsh] at s2
  let r2 := setNat r1 ns (AVM.frameGet s.frame b &&& 31).toNat
  have s3 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
    hfn hi2 rfl (by omega) (by omega) ht0
  let vsh := AVM.frameGet s.frame a <<< (AVM.frameGet s.frame b &&& 31)
  have hsh2 : evalBinOp opShl (nthNat r2 a.toNat % u64Mod) (nthNat r2 ns % u64Mod) =
      vsh.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
      hregs.2.2 a.toNat ha, u64_toNat_mod, nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega),
      u64_toNat_mod]
    have h31 := u64_and31_lt32 (AVM.frameGet s.frame b)
    have h64 : (AVM.frameGet s.frame b &&& 31).toNat < 64 := by omega
    unfold evalBinOp
    change ((AVM.frameGet s.frame a).toNat <<< ((AVM.frameGet s.frame b &&& 31).toNat % 64)) %
        u64Mod = _
    simp only [vsh, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h64]
  rw [hsh2] at s3
  let r3 := setNat r2 d.toNat vsh.toNat
  have s4 := reach_emitMask32 (st := { st with pc := st.pc + 3, regs := r3 })
    hfn (by simpa [Nat.add_assoc] using hsl2) (by omega) ht0 (by omega)
    (by simp [r3, r2, r1, setNat_length, hrlen])
  have hmk : Nat.land (nthNat r3 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod =
      (vsh &&& mask32).toNat := by
    rw [nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega), u64_toNat_mod]
    exact mask32_land_u64 vsh
  rw [hmk] at s4
  have hreach : LqbReachIn m 5 st
      { st with
        pc := st.pc + 5
        regs := setNat (setNat r3 ns 0xFFFFFFFF) d.toNat (vsh &&& mask32).toNat } := by
    simpa [Nat.add_assoc] using ((s1.trans s2).trans s3).trans s4
  have hrr := regsRel_set_slot (regsRel_set_scratch (regsRel_set_slot
    (regsRel_set_scratch (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 31))
      (Nat.le_refl ns) (v := (AVM.frameGet s.frame b &&& 31).toNat)) hd vsh)
    (Nat.le_refl ns) (v := 0xFFFFFFFF)) hd (vsh &&& mask32)
  simp only [AVM.frameSet, List.set_set] at hrr
  exact ⟨5, _, st.mem, st.pc + 5, hreach, hrr, hmem, rfl, rfl,
    .inl ⟨rfl, by simp [emitMask32], rfl⟩⟩

private theorem coreSim_srlzw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a b : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat 31, mkBin opBand fn.numSlots.toNat b.toNat fn.numSlots.toNat,
        mkBin opLshr d.toNat a.toNat fn.numSlots.toNat]) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          (AVM.frameGet s.frame a >>> (AVM.frameGet s.frame b &&& 31)) }
      st [mkConstLo fn.numSlots.toNat 31, mkBin opBand fn.numSlots.toNat b.toNat fn.numSlots.toNat,
        mkBin opLshr d.toNat a.toNat fn.numSlots.toNat]
      (.srlzw d a b) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 31) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opBand ns b.toNat ns) := by
    simpa using hslice 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkBin opLshr d.toNat a.toNat ns) := by
    simpa using hslice 2 (by simp)
  have s1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 31 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns 31
  have s2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl ht0 (by omega) ht0
  have hsh : evalBinOp opBand (nthNat r1 b.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      (AVM.frameGet s.frame b &&& 31).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 b.toNat hb, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    have : (31 : Nat) % u64Mod = (31 : UInt64).toNat := by decide
    rw [this]; unfold evalBinOp
    change ((AVM.frameGet s.frame b).toNat &&& (31 : UInt64).toNat) % u64Mod = _
    rw [← UInt64.toNat_and, u64_toNat_mod]
  rw [hsh] at s2
  let r2 := setNat r1 ns (AVM.frameGet s.frame b &&& 31).toNat
  have s3 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
    hfn hi2 rfl (by omega) (by omega) ht0
  have hsh2 : evalBinOp opLshr (nthNat r2 a.toNat % u64Mod) (nthNat r2 ns % u64Mod) =
      (AVM.frameGet s.frame a >>> (AVM.frameGet s.frame b &&& 31)).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
      hregs.2.2 a.toNat ha, u64_toNat_mod, nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega),
      u64_toNat_mod]
    have h31 := u64_and31_lt32 (AVM.frameGet s.frame b)
    have h64 : (AVM.frameGet s.frame b &&& 31).toNat < 64 := by omega
    unfold evalBinOp
    change ((AVM.frameGet s.frame a).toNat % u64Mod) >>>
        ((AVM.frameGet s.frame b &&& 31).toNat % 64) = _
    rw [u64_toNat_mod, Nat.mod_eq_of_lt h64, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h64]
  rw [hsh2] at s3
  have hreach : LqbReachIn m 3 st
      { st with
        pc := st.pc + 3
        regs := setNat r2 d.toNat
          (AVM.frameGet s.frame a >>> (AVM.frameGet s.frame b &&& 31)).toNat } := by
    simpa [Nat.add_assoc] using (s1.trans s2).trans s3
  exact ⟨3, _, st.mem, st.pc + 3, hreach,
    regsRel_set_slot (regsRel_set_scratch (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 31))
      (Nat.le_refl ns) (v := (AVM.frameGet s.frame b &&& 31).toNat)) hd _,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

private theorem coreSim_srazw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a b : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      ([mkConstLo fn.numSlots.toNat 32,
        mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
        mkConstLo (fn.numSlots.toNat + 2) 31,
        mkBin opBand (fn.numSlots.toNat + 2) b.toNat (fn.numSlots.toNat + 2),
        mkBin opAdd fn.numSlots.toNat fn.numSlots.toNat (fn.numSlots.toNat + 2),
        mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat] ++
        emitMask32 d.toNat fn.numSlots.toNat)) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          (evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) }
      st ([mkConstLo fn.numSlots.toNat 32,
        mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
        mkConstLo (fn.numSlots.toNat + 2) 31,
        mkBin opBand (fn.numSlots.toNat + 2) b.toNat (fn.numSlots.toNat + 2),
        mkBin opAdd fn.numSlots.toNat fn.numSlots.toNat (fn.numSlots.toNat + 2),
        mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat] ++
        emitMask32 d.toNat fn.numSlots.toNat)
      (.srazw d a b) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have ht1 : ns + 1 < fn0.numRegs := by omega
  have ht2 : ns + 2 < fn0.numRegs := by omega
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 32) := by simpa using hsl1 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opShl (ns + 1) a.toNat ns) := by
    simpa using hsl1 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkConstLo (ns + 2) 31) := by
    simpa using hsl1 2 (by simp)
  have hi3 : getInstr? fn0.code (st.pc + 3) = some (mkBin opBand (ns + 2) b.toNat (ns + 2)) := by
    simpa using hsl1 3 (by simp)
  have hi4 : getInstr? fn0.code (st.pc + 4) = some (mkBin opAdd ns ns (ns + 2)) := by
    simpa using hsl1 4 (by simp)
  have hi5 : getInstr? fn0.code (st.pc + 5) = some (mkBin opAshr d.toNat (ns + 1) ns) := by
    simpa using hsl1 5 (by simp)
  have s0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 32 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns 32
  let va32 := AVM.frameGet s.frame a <<< 32
  have s1 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl ht1 (by omega) ht0
  have hv1 : evalBinOp opShl (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      va32.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    simp [evalBinOp, va32, UInt64.toNat_shiftLeft, u64Mod]; rfl
  rw [hv1] at s1
  let r2 := setNat r1 (ns + 1) va32.toNat
  have s2 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
      { st with pc := st.pc + 3, regs := setNat r2 (ns + 2) 31 } := by
    simpa [u32Mod, Nat.add_assoc] using
      reach_constLo (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 ht2
  let r3 := setNat r2 (ns + 2) 31
  have s3 := reach_bin (st := { st with pc := st.pc + 3, regs := r3 })
    hfn hi3 rfl ht2 (by omega) ht2
  have hv3 : evalBinOp opBand (nthNat r3 b.toNat % u64Mod) (nthNat r3 (ns + 2) % u64Mod) =
      (AVM.frameGet s.frame b &&& 31).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 b.toNat hb, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega)]
    have : (31 : Nat) % u64Mod = (31 : UInt64).toNat := by decide
    rw [this]; unfold evalBinOp
    change ((AVM.frameGet s.frame b).toNat &&& (31 : UInt64).toNat) % u64Mod = _
    rw [← UInt64.toNat_and, u64_toNat_mod]
  rw [hv3] at s3
  let r4 := setNat r3 (ns + 2) (AVM.frameGet s.frame b &&& 31).toNat
  have s4 := reach_bin (st := { st with pc := st.pc + 4, regs := r4 }) hfn hi4 rfl ht0 ht0 ht2
  let shU := (32 : UInt64) + (AVM.frameGet s.frame b &&& 31)
  have h31 := u64_and31_lt32 (AVM.frameGet s.frame b)
  have hv4 : evalBinOp opAdd (nthNat r4 ns % u64Mod) (nthNat r4 (ns + 2) % u64Mod) =
      shU.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_eq _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r3, r2, r1, setNat_length]; omega), u64_toNat_mod]
    simp [evalBinOp, shU, UInt64.toNat_add, u64Mod]
  rw [hv4] at s4
  let r5 := setNat r4 ns shU.toNat
  have s5 := reach_bin (st := { st with pc := st.pc + 5, regs := r5 })
    hfn hi5 rfl (by omega) ht1 ht0
  let vash := evalSra64 va32 shU
  have hv5 : evalBinOp opAshr (nthNat r5 (ns + 1) % u64Mod) (nthNat r5 ns % u64Mod) =
      vash.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r1, setNat_length]; omega), u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by simp [r4, r3, r2, r1, setNat_length]; omega), u64_toNat_mod]
    exact ashr64_eq_evalSra64 va32 shU
  rw [hv5] at s5
  let r6 := setNat r5 d.toNat vash.toNat
  have s6 := reach_emitMask32 (st := { st with pc := st.pc + 6, regs := r6 })
    hfn (by simpa [Nat.add_assoc] using hsl2) (by omega) ht0 (by omega)
    (by simp [r6, r5, r4, r3, r2, r1, setNat_length, hrlen])
  have hsh_and : shU &&& 63 = shU := by
    apply UInt64.toNat_inj.mp
    have hshlt : shU.toNat < 64 := by
      simp only [shU, UInt64.toNat_add]
      have h32 : (32 : UInt64).toNat = 32 := rfl
      rw [h32, Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt64.toNat_and]; change shU.toNat &&& (2 ^ 6 - 1) = shU.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hshlt]
  have hvash_eq : (vash &&& mask32) =
      evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) := by
    simp [vash, evalSra64, evalSrazw, hsh_and, va32, shU]
  have hmk : Nat.land (nthNat r6 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod =
      (evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)).toNat := by
    rw [nthNat_setNat_eq _ _ _ (by simp [r5, r4, r3, r2, r1, setNat_length]; omega),
      u64_toNat_mod, ← hvash_eq]
    exact mask32_land_u64 vash
  rw [hmk] at s6
  have hreach : LqbReachIn m 8 st
      { st with
        pc := st.pc + 8
        regs := setNat (setNat r6 ns 0xFFFFFFFF) d.toNat
          (evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)).toNat } := by
    simpa [Nat.add_assoc] using (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6
  have hrr := regsRel_set_slot (regsRel_set_scratch (regsRel_set_slot
    (regsRel_set_scratch (regsRel_set_scratch (regsRel_set_scratch (regsRel_set_scratch
      (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 32))
      (by omega : ns ≤ ns + 1) (v := va32.toNat))
      (by omega : ns ≤ ns + 2) (v := 31))
      (by omega : ns ≤ ns + 2) (v := (AVM.frameGet s.frame b &&& 31).toNat))
      (Nat.le_refl ns) (v := shU.toNat))
    hd vash) (Nat.le_refl ns) (v := 0xFFFFFFFF)) hd
    (evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b))
  simp only [AVM.frameSet, List.set_set] at hrr
  exact ⟨8, _, st.mem, st.pc + 8, hreach, hrr, hmem, rfl, rfl,
    .inl ⟨rfl, by simp [emitMask32], rfl⟩⟩

private theorem coreSim_addizw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a : Slot} {imm : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      (emitConst64 fn.numSlots.toNat imm ++ [mkBin opAdd d.toNat a.toNat fn.numSlots.toNat] ++
        emitMask32 d.toNat fn.numSlots.toNat)) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d ((AVM.frameGet s.frame a + imm) &&& mask32) }
      st (emitConst64 fn.numSlots.toNat imm ++ [mkBin opAdd d.toNat a.toNat fn.numSlots.toNat] ++
        emitMask32 d.toNat fn.numSlots.toNat)
      (.addizw d a imm) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  obtain ⟨hsl12, hsl3⟩ := lqbSliceAt_drop hslice
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hsl12
  have hr1 := reach_emitConst64 (dst := ns) (v := imm) hfn hsl1 ht0 hrlen
  let r1 := setNat st.regs ns imm.toNat
  have hi1 : getInstr? fn0.code (st.pc + (emitConst64 ns imm).length) =
      some (mkBin opAdd d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
  have hr2 := reach_bin (st := { st with pc := st.pc + (emitConst64 ns imm).length, regs := r1 })
    hfn hi1 rfl (by omega) (by omega) ht0
  let vadd := AVM.frameGet s.frame a + imm
  have hev : evalBinOp opAdd (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      vadd.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
    simp [evalBinOp, vadd, UInt64.toNat_add, u64Mod]; rfl
  rw [hev] at hr2
  let r2 := setNat r1 d.toNat vadd.toNat
  have hr3 := reach_emitMask32
    (st := { st with pc := st.pc + (emitConst64 ns imm).length + 1, regs := r2 })
    hfn (by simpa [List.length_append, Nat.add_assoc] using hsl3) (by omega) ht0 (by omega)
    (by simp [r2, r1, setNat_length, hrlen])
  have hmk : Nat.land (nthNat r2 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod =
      (vadd &&& mask32).toNat := by
    rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
    exact mask32_land_u64 vadd
  rw [hmk] at hr3
  let ch := emitConst64 ns imm ++ [mkBin opAdd d.toNat a.toNat ns] ++ emitMask32 d.toNat ns
  have hreach : LqbReachIn m ch.length st
      { st with
        pc := st.pc + ch.length
        regs := setNat (setNat r2 ns 0xFFFFFFFF) d.toNat (vadd &&& mask32).toNat } := by
    simpa [ch, List.length_append, Nat.add_assoc, emitMask32] using (hr1.trans hr2).trans hr3
  have hrr := regsRel_set_slot (regsRel_set_scratch (regsRel_set_slot
    (regsRel_set_scratch hregs (Nat.le_refl ns) (v := imm.toNat)) hd vadd)
    (Nat.le_refl ns) (v := 0xFFFFFFFF)) hd (vadd &&& mask32)
  simp only [AVM.frameSet, List.set_set] at hrr
  exact ⟨ch.length, _, st.mem, st.pc + ch.length, hreach, hrr, hmem,
    rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

private theorem coreSim_sllizw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a : Slot} {amt : UInt8}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      ([mkConstLo fn.numSlots.toNat (amt.toNat % 32),
        mkBin opShl d.toNat a.toNat fn.numSlots.toNat] ++ emitMask32 d.toNat fn.numSlots.toNat)) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          ((AVM.frameGet s.frame a <<< (amt &&& 31).toUInt64) &&& mask32) }
      st ([mkConstLo fn.numSlots.toNat (amt.toNat % 32),
        mkBin opShl d.toNat a.toNat fn.numSlots.toNat] ++ emitMask32 d.toNat fn.numSlots.toNat)
      (.sllizw d a amt) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns (amt.toNat % 32)) := by
    simpa using hsl1 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opShl d.toNat a.toNat ns) := by
    simpa using hsl1 1 (by simp)
  have s1 : LqbReachIn m 1 st
      { st with pc := st.pc + 1, regs := setNat st.regs ns (amt.toNat % 32) } := by
    have hm : (amt.toNat % 32) % u32Mod = amt.toNat % 32 :=
      Nat.mod_eq_of_lt (by unfold u32Mod; omega)
    simpa [hm] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns (amt.toNat % 32)
  let vsh := AVM.frameGet s.frame a <<< (amt &&& 31).toUInt64
  have s2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl (by omega) (by omega) ht0
  have hev : evalBinOp opShl (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) = vsh.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    have h31 := u8_and31_toUInt64_toNat amt
    simp only [evalBinOp, vsh, UInt64.toNat_shiftLeft, h31,
      Nat.mod_eq_of_lt (by unfold u64Mod; omega : amt.toNat % 32 < u64Mod),
      Nat.mod_eq_of_lt (by omega : amt.toNat % 32 < 64)]; rfl
  rw [hev] at s2
  let r2 := setNat r1 d.toNat vsh.toNat
  have s3 := reach_emitMask32 (st := { st with pc := st.pc + 2, regs := r2 })
    hfn (by simpa [Nat.add_assoc] using hsl2) (by omega) ht0 (by omega)
    (by simp [r2, r1, setNat_length, hrlen])
  have hmk : Nat.land (nthNat r2 d.toNat % u64Mod) 0xFFFFFFFF % u64Mod =
      (vsh &&& mask32).toNat := by
    rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod]
    exact mask32_land_u64 vsh
  rw [hmk] at s3
  have hreach : LqbReachIn m 4 st
      { st with
        pc := st.pc + 4
        regs := setNat (setNat r2 ns 0xFFFFFFFF) d.toNat (vsh &&& mask32).toNat } := by
    simpa [Nat.add_assoc] using (s1.trans s2).trans s3
  have hrr := regsRel_set_slot (regsRel_set_scratch (regsRel_set_slot
    (regsRel_set_scratch hregs (Nat.le_refl ns) (v := amt.toNat % 32)) hd vsh)
    (Nat.le_refl ns) (v := 0xFFFFFFFF)) hd (vsh &&& mask32)
  simp only [AVM.frameSet, List.set_set] at hrr
  exact ⟨4, _, st.mem, st.pc + 4, hreach, hrr, hmem, rfl, rfl,
    .inl ⟨rfl, by simp [emitMask32], rfl⟩⟩

private theorem coreSim_sraiw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a : Slot} {amt : UInt8}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat 32,
        mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
        mkConstLo fn.numSlots.toNat (32 + amt.toNat % 32),
        mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat]) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (evalSraiw amt (AVM.frameGet s.frame a)) }
      st [mkConstLo fn.numSlots.toNat 32,
        mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
        mkConstLo fn.numSlots.toNat (32 + amt.toNat % 32),
        mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat]
      (.sraiw d a amt) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have ht1 : ns + 1 < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 32) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opShl (ns + 1) a.toNat ns) := by
    simpa using hslice 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkConstLo ns (32 + amt.toNat % 32)) := by
    simpa using hslice 2 (by simp)
  have hi3 : getInstr? fn0.code (st.pc + 3) = some (mkBin opAshr d.toNat (ns + 1) ns) := by
    simpa using hslice 3 (by simp)
  have s0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 32 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns 32
  let va32 := AVM.frameGet s.frame a <<< 32
  have s1 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl ht1 (by omega) ht0
  have hv1 : evalBinOp opShl (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      va32.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    simp [evalBinOp, va32, UInt64.toNat_shiftLeft, u64Mod]; rfl
  rw [hv1] at s1
  let r2 := setNat r1 (ns + 1) va32.toNat
  have s2 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
      { st with pc := st.pc + 3, regs := setNat r2 ns (32 + amt.toNat % 32) } := by
    have hm : (32 + amt.toNat % 32) % u32Mod = 32 + amt.toNat % 32 :=
      Nat.mod_eq_of_lt (by unfold u32Mod; omega)
    simpa [hm, Nat.add_assoc] using
      reach_constLo (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 ht0
  let r3 := setNat r2 ns (32 + amt.toNat % 32)
  have s3 := reach_bin (st := { st with pc := st.pc + 3, regs := r3 })
    hfn hi3 rfl (by omega) ht1 ht0
  have hv3 : evalBinOp opAshr (nthNat r3 (ns + 1) % u64Mod) (nthNat r3 ns % u64Mod) =
      (evalSraiw amt (AVM.frameGet s.frame a)).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r1, setNat_length]; omega), u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega),
      Nat.mod_eq_of_lt (by unfold u64Mod; omega)]
    let shU : UInt64 := 32 + (amt &&& 31).toUInt64
    have hshU : shU.toNat = 32 + amt.toNat % 32 := by
      have h31 := u8_and31_toUInt64_toNat amt
      have h32 : (32 : UInt64).toNat = 32 := rfl
      simp only [shU, UInt64.toNat_add, h32, h31]
      exact Nat.mod_eq_of_lt (by omega)
    have hsh_and : shU &&& 63 = shU := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and]
      change shU.toNat &&& (2 ^ 6 - 1) = shU.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    rw [← hshU]; change ashr64 va32.toNat shU.toNat = _
    rw [ashr64_eq_evalSra64, evalSra64, evalSraiw, hsh_and]
  rw [hv3] at s3
  exact ⟨4, _, st.mem, st.pc + 4, by simpa [Nat.add_assoc] using ((s0.trans s1).trans s2).trans s3,
    regsRel_set_slot (regsRel_set_scratch (regsRel_set_scratch
      (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 32))
      (by omega : ns ≤ ns + 1) (v := va32.toNat))
      (Nat.le_refl ns) (v := 32 + amt.toNat % 32)) hd _,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

private theorem coreSim_sext {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {ci : CoreOp}
    {d a : Slot} {sh : UInt8}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hsh : sh.toNat < 64)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat sh.toNat,
        mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
        mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat])
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (sext64 sh (AVM.frameGet s.frame a)).toUInt64 }
      st [mkConstLo fn.numSlots.toNat sh.toNat,
        mkBin opShl (fn.numSlots.toNat + 1) a.toNat fn.numSlots.toNat,
        mkBin opAshr d.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat] ci := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have ht1 : ns + 1 < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns sh.toNat) := by
    simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opShl (ns + 1) a.toNat ns) := by
    simpa using hslice 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkBin opAshr d.toNat (ns + 1) ns) := by
    simpa using hslice 2 (by simp)
  have hm : sh.toNat % u32Mod = sh.toNat := Nat.mod_eq_of_lt (by unfold u32Mod; omega)
  have s0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns sh.toNat } := by
    simpa [hm] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns sh.toNat
  let vsh := AVM.frameGet s.frame a <<< sh.toUInt64
  have s1 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl ht1 (by omega) ht0
  have hv1 : evalBinOp opShl (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) = vsh.toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega),
      Nat.mod_eq_of_lt (by unfold u64Mod; omega : sh.toNat < u64Mod)]
    simp only [evalBinOp, vsh, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt hsh]; rfl
  rw [hv1] at s1
  let r2 := setNat r1 (ns + 1) vsh.toNat
  have s2 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 })
    hfn hi2 rfl (by omega) ht1 ht0
  have hv2 : evalBinOp opAshr (nthNat r2 (ns + 1) % u64Mod) (nthNat r2 ns % u64Mod) =
      (sext64 sh (AVM.frameGet s.frame a)).toUInt64.toNat := by
    rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega), u64_toNat_mod,
      nthNat_setNat_ne _ _ _ _ (by omega), nthNat_setNat_eq _ _ _ (by omega),
      Nat.mod_eq_of_lt (by unfold u64Mod; omega : sh.toNat < u64Mod)]
    have hshU : sh.toUInt64.toNat = sh.toNat := UInt8.toNat_toUInt64 sh
    have hsh_and : sh.toUInt64 &&& 63 = sh.toUInt64 := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and, hshU]
      change sh.toNat &&& (2 ^ 6 - 1) = sh.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hsh]
    rw [← hshU]; change ashr64 vsh.toNat sh.toUInt64.toNat = _
    rw [ashr64_eq_evalSra64, evalSra64, sext64, hsh_and]
  rw [hv2] at s2
  exact ⟨3, _, st.mem, st.pc + 3, by simpa [Nat.add_assoc] using (s0.trans s1).trans s2,
    regsRel_set_slot (regsRel_set_scratch (regsRel_set_scratch hregs (Nat.le_refl ns)
      (v := sh.toNat)) (by omega : ns ≤ ns + 1) (v := vsh.toNat)) hd _,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem coreSim_select {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d c a b : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (hc : c.toNat < fn.numSlots.toNat)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat 0,
        mkBin opCeq fn.numSlots.toNat c.toNat fn.numSlots.toNat,
        mkConstLo (fn.numSlots.toNat + 1) 0,
        mkBin opSub fn.numSlots.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat,
        mkBin opBxor (fn.numSlots.toNat + 1) a.toNat b.toNat,
        mkBin opBand (fn.numSlots.toNat + 1) (fn.numSlots.toNat + 1) fn.numSlots.toNat,
        mkBin opBxor d.toNat a.toNat (fn.numSlots.toNat + 1)]) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d
          (if AVM.frameGet s.frame c != 0 then AVM.frameGet s.frame a
            else AVM.frameGet s.frame b) }
      st [mkConstLo fn.numSlots.toNat 0,
        mkBin opCeq fn.numSlots.toNat c.toNat fn.numSlots.toNat,
        mkConstLo (fn.numSlots.toNat + 1) 0,
        mkBin opSub fn.numSlots.toNat (fn.numSlots.toNat + 1) fn.numSlots.toNat,
        mkBin opBxor (fn.numSlots.toNat + 1) a.toNat b.toNat,
        mkBin opBand (fn.numSlots.toNat + 1) (fn.numSlots.toNat + 1) fn.numSlots.toNat,
        mkBin opBxor d.toNat a.toNat (fn.numSlots.toNat + 1)]
      (.select d c a b) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have ht1 : ns + 1 < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 0) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opCeq ns c.toNat ns) := by
    simpa using hslice 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkConstLo (ns + 1) 0) := by
    simpa using hslice 2 (by simp)
  have hi3 : getInstr? fn0.code (st.pc + 3) = some (mkBin opSub ns (ns + 1) ns) := by
    simpa using hslice 3 (by simp)
  have hi4 : getInstr? fn0.code (st.pc + 4) = some (mkBin opBxor (ns + 1) a.toNat b.toNat) := by
    simpa using hslice 4 (by simp)
  have hi5 : getInstr? fn0.code (st.pc + 5) = some (mkBin opBand (ns + 1) (ns + 1) ns) := by
    simpa using hslice 5 (by simp)
  have hi6 : getInstr? fn0.code (st.pc + 6) = some (mkBin opBxor d.toNat a.toNat (ns + 1)) := by
    simpa using hslice 6 (by simp)
  have s0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 0 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns 0
  have s1 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl ht0 (by omega) ht0
  let isZero : Bool := AVM.frameGet s.frame c == 0
  have hv1 : evalBinOp opCeq (nthNat r1 c.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      if isZero then 1 else 0 := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 c.toNat hc, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    simp only [evalBinOp, u64_toNat_mod, Nat.zero_mod, isZero]
    change (if Nat.beq (AVM.frameGet s.frame c).toNat 0 then 1 else 0) = _
    by_cases h : AVM.frameGet s.frame c = 0
    · simp [h]
    · simp [h, u64_ne_zero_beq_false h]
  rw [hv1] at s1
  let r2 := setNat r1 ns (if isZero then 1 else 0)
  have s2 : LqbReachIn m 1 { st with pc := st.pc + 2, regs := r2 }
      { st with pc := st.pc + 3, regs := setNat r2 (ns + 1) 0 } := by
    simpa [u32Mod, Nat.add_assoc] using
      reach_constLo (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 ht1
  let r3 := setNat r2 (ns + 1) 0
  have s3 := reach_bin (st := { st with pc := st.pc + 3, regs := r3 }) hfn hi3 rfl ht0 ht1 ht0
  let msk : UInt64 := if isZero then RB64.mask64 else 0
  have hv3 : evalBinOp opSub (nthNat r3 (ns + 1) % u64Mod) (nthNat r3 ns % u64Mod) =
      msk.toNat := by
    rw [nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega),
      nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r1, setNat_length]; omega)]
    simp only [msk]
    cases isZero <;> decide
  rw [hv3] at s3
  let r4 := setNat r3 ns msk.toNat
  have s4 := reach_bin (st := { st with pc := st.pc + 4, regs := r4 })
    hfn hi4 rfl ht1 (by omega) (by omega)
  let xab := AVM.frameGet s.frame a ^^^ AVM.frameGet s.frame b
  have hv4 : evalBinOp opBxor (nthNat r4 a.toNat % u64Mod) (nthNat r4 b.toNat % u64Mod) =
      xab.toNat := by
    have hne_a : ∀ k, ns ≤ k → k ≠ a.toNat := fun k hk => by omega
    have hne_b : ∀ k, ns ≤ k → k ≠ b.toNat := fun k hk => by omega
    rw [nthNat_setNat_ne _ _ _ _ (hne_a ns (Nat.le_refl _)),
      nthNat_setNat_ne _ _ _ _ (hne_a (ns + 1) (by omega)),
      nthNat_setNat_ne _ _ _ _ (hne_a ns (Nat.le_refl _)),
      nthNat_setNat_ne _ _ _ _ (hne_a ns (Nat.le_refl _)),
      nthNat_setNat_ne _ _ _ _ (hne_b ns (Nat.le_refl _)),
      nthNat_setNat_ne _ _ _ _ (hne_b (ns + 1) (by omega)),
      nthNat_setNat_ne _ _ _ _ (hne_b ns (Nat.le_refl _)),
      nthNat_setNat_ne _ _ _ _ (hne_b ns (Nat.le_refl _)),
      hregs.2.2 a.toNat ha, hregs.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod]
    unfold evalBinOp
    change ((AVM.frameGet s.frame a).toNat ^^^ (AVM.frameGet s.frame b).toNat) % u64Mod = _
    rw [← UInt64.toNat_xor, u64_toNat_mod]
  rw [hv4] at s4
  let r5 := setNat r4 (ns + 1) xab.toNat
  have s5 := reach_bin (st := { st with pc := st.pc + 5, regs := r5 }) hfn hi5 rfl ht1 ht1 ht0
  have hv5 : evalBinOp opBand (nthNat r5 (ns + 1) % u64Mod) (nthNat r5 ns % u64Mod) =
      (xab &&& msk).toNat := by
    rw [nthNat_setNat_eq _ _ _ (by simp [r4, r3, r2, r1, setNat_length]; omega), u64_toNat_mod,
      nthNat_setNat_ne _ _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r3, r2, r1, setNat_length]; omega), u64_toNat_mod]
    unfold evalBinOp
    change (xab.toNat &&& msk.toNat) % u64Mod = _
    rw [← UInt64.toNat_and, u64_toNat_mod]
  rw [hv5] at s5
  let r6 := setNat r5 (ns + 1) (xab &&& msk).toNat
  have s6 := reach_bin (st := { st with pc := st.pc + 6, regs := r6 })
    hfn hi6 rfl (by omega) (by omega) ht1
  let resU : UInt64 := if AVM.frameGet s.frame c != 0 then AVM.frameGet s.frame a
    else AVM.frameGet s.frame b
  have hv6 : evalBinOp opBxor (nthNat r6 a.toNat % u64Mod) (nthNat r6 (ns + 1) % u64Mod) =
      resU.toNat := by
    have hne_a : ∀ k, ns ≤ k → k ≠ a.toNat := fun k hk => by omega
    rw [nthNat_setNat_ne _ _ _ _ (hne_a (ns + 1) (by omega)),
      nthNat_setNat_ne _ _ _ _ (hne_a (ns + 1) (by omega)),
      nthNat_setNat_ne _ _ _ _ (hne_a ns (Nat.le_refl _)),
      nthNat_setNat_ne _ _ _ _ (hne_a (ns + 1) (by omega)),
      nthNat_setNat_ne _ _ _ _ (hne_a ns (Nat.le_refl _)),
      nthNat_setNat_ne _ _ _ _ (hne_a ns (Nat.le_refl _)),
      hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by simp [r5, r4, r3, r2, r1, setNat_length]; omega), u64_toNat_mod]
    have hsel : AVM.frameGet s.frame a ^^^ (xab &&& msk) = resU := by
      apply UInt64.toBitVec_inj.mp
      by_cases hcz : AVM.frameGet s.frame c = 0
      · have hb : (AVM.frameGet s.frame c == 0) = true := beq_iff_eq.mpr hcz
        simp only [resU, msk, isZero, xab, bne, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change (AVM.frameGet s.frame a).toBitVec ^^^
          (((AVM.frameGet s.frame a).toBitVec ^^^ (AVM.frameGet s.frame b).toBitVec) &&&
            BitVec.allOnes 64) = (AVM.frameGet s.frame b).toBitVec
        rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      · have hb : (AVM.frameGet s.frame c == 0) = false := beq_false_of_ne hcz
        simp only [resU, msk, isZero, xab, bne, hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        change (AVM.frameGet s.frame a).toBitVec ^^^
          (((AVM.frameGet s.frame a).toBitVec ^^^ (AVM.frameGet s.frame b).toBitVec) &&& 0#64) =
          (AVM.frameGet s.frame a).toBitVec
        rw [BitVec.and_zero, BitVec.xor_zero]
    unfold evalBinOp; rw [← hsel]
    change ((AVM.frameGet s.frame a).toNat ^^^ (xab &&& msk).toNat) % u64Mod = _
    rw [← UInt64.toNat_xor, u64_toNat_mod]
  rw [hv6] at s6
  have hreach : LqbReachIn m 7 st
      { st with pc := st.pc + 7, regs := setNat r6 d.toNat resU.toNat } := by
    simpa [Nat.add_assoc] using
      (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6
  have hrr := regsRel_set_slot (regsRel_set_scratch (regsRel_set_scratch (regsRel_set_scratch
    (regsRel_set_scratch (regsRel_set_scratch
      (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 0))
      (Nat.le_refl ns) (v := if isZero then 1 else 0))
      (by omega : ns ≤ ns + 1) (v := 0))
      (Nat.le_refl ns) (v := msk.toNat))
      (by omega : ns ≤ ns + 1) (v := xab.toNat))
      (by omega : ns ≤ ns + 1) (v := (xab &&& msk).toNat)) hd resU
  exact ⟨7, _, st.mem, st.pc + 7, hreach, hrr, hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

private theorem coreSim_beqz {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {c : Slot} {tgt : UInt32}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hc : c.toNat < fn.numSlots.toNat)
    (htlo : fn.entry.toNat ≤ tgt.toNat) (hthi : tgt.toNat < fn.entry.toNat + fn.codeLen.toNat)
    (htgt_lt : nthNat pcOff (tgt.toNat - fn.entry.toNat) < fn0.code.length)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat 0, mkBin opCeq fn.numSlots.toNat c.toNat fn.numSlots.toNat,
        mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))]) :
    CoreSimPost m fn pcOff s
      { s with pc := if AVM.frameGet s.frame c == 0 then tgt.toNat else s.pc + 1 }
      st [mkConstLo fn.numSlots.toNat 0, mkBin opCeq fn.numSlots.toNat c.toNat fn.numSlots.toNat,
        mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))]
      (.beqz c tgt) := by
  let ns := fn.numSlots.toNat
  let mapTgt (t : UInt32) : Nat := nthNat pcOff (t.toNat - fn.entry.toNat)
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 0) := by simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opCeq ns c.toNat ns) := by
    simpa using hslice 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkJnz ns (mapTgt tgt)) := by
    simpa using hslice 2 (by simp)
  have s0 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 0 } := by
    simpa [u32Mod] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns 0
  have s1 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl ht0 (by omega) ht0
  let cond : Bool := AVM.frameGet s.frame c == 0
  have hev : evalBinOp opCeq (nthNat r1 c.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      if cond then 1 else 0 := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 c.toNat hc, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    simp only [evalBinOp, u64_toNat_mod, Nat.zero_mod, cond]
    change (if Nat.beq (AVM.frameGet s.frame c).toNat 0 then 1 else 0) = _
    by_cases h : AVM.frameGet s.frame c = 0
    · simp [h]
    · simp [h, u64_ne_zero_beq_false h]
  rw [hev] at s1
  let r2 := setNat r1 ns (if cond then 1 else 0)
  have s2 := reach_jnz_branch (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 ht0 htgt_lt
  have hrt0 : nthNat r2 ns % u64Mod = if cond then 1 else 0 := by
    rw [nthNat_setNat_eq _ _ _ (by rw [setNat_length]; omega)]; cases cond <;> decide
  rw [hrt0] at s2
  have hrr := regsRel_set_scratch (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 0))
    (Nat.le_refl ns) (v := if cond then 1 else 0)
  cases hcond : cond
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at s2
    exact ⟨3, r2, st.mem, st.pc + 3, by simpa [Nat.add_assoc] using (s0.trans s1).trans s2,
      hrr, hmem, rfl, rfl, .inl ⟨by simp [cond] at hcond; simp [hcond], rfl, rfl⟩⟩
  · simp only [hcond, ↓reduceIte] at s2
    exact ⟨3, r2, st.mem, mapTgt tgt, by simpa [Nat.add_assoc] using (s0.trans s1).trans s2,
      hrr, hmem, rfl, rfl, .inr ⟨by simp [cond] at hcond; simp [hcond, htlo],
        by simp [cond] at hcond; simp [hcond, hthi],
        by simp [cond] at hcond; simp [hcond, mapTgt]⟩⟩

private theorem coreSim_br_pos {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {ci : CoreOp}
    {op : Nat} {a b : Slot} {tgt : UInt32} {cond : Bool}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (htlo : fn.entry.toNat ≤ tgt.toNat) (hthi : tgt.toNat < fn.entry.toNat + fn.codeLen.toNat)
    (htgt_lt : nthNat pcOff (tgt.toNat - fn.entry.toNat) < fn0.code.length)
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (AVM.frameGet s.frame b).toNat =
      if cond then 1 else 0)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkBin op fn.numSlots.toNat a.toNat b.toNat,
        mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))])
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s
      { s with pc := if cond then tgt.toNat else s.pc + 1 }
      st [mkBin op fn.numSlots.toNat a.toNat b.toNat,
        mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))] ci := by
  let ns := fn.numSlots.toNat
  let mapTgt (t : UInt32) : Nat := nthNat pcOff (t.toNat - fn.entry.toNat)
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkBin op ns a.toNat b.toNat) := by
    simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkJnz ns (mapTgt tgt)) := by
    simpa using hslice 1 (by simp)
  have s0 := reach_bin hfn hi0 hop ht0 (by omega) (by omega)
  simp only [AVM.frameGet] at hev
  rw [hregs.2.2 a.toNat ha, hregs.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod, hev] at s0
  let r1 := setNat st.regs ns (if cond then 1 else 0)
  have s1 := reach_jnz_branch (st := { st with pc := st.pc + 1, regs := r1 }) hfn hi1 ht0 htgt_lt
  have hrt0 : nthNat r1 ns % u64Mod = if cond then 1 else 0 := by
    rw [nthNat_setNat_eq _ _ _ (by omega)]; cases cond <;> decide
  rw [hrt0] at s1
  have hrr := regsRel_set_scratch hregs (Nat.le_refl ns) (v := if cond then 1 else 0)
  cases hcond : cond
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at s1 ⊢
    exact ⟨2, r1, st.mem, st.pc + 2, by simpa [Nat.add_assoc] using s0.trans s1,
      hrr, hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩
  · simp only [hcond, ↓reduceIte] at s1 ⊢
    exact ⟨2, r1, st.mem, mapTgt tgt, by simpa [Nat.add_assoc] using s0.trans s1,
      hrr, hmem, rfl, rfl, .inr ⟨htlo, hthi, rfl⟩⟩

private theorem coreSim_br_neg {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {ci : CoreOp}
    {op : Nat} {a b : Slot} {tgt : UInt32} {cond : Bool}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (htlo : fn.entry.toNat ≤ tgt.toNat) (hthi : tgt.toNat < fn.entry.toNat + fn.codeLen.toNat)
    (htgt_lt : nthNat pcOff (tgt.toNat - fn.entry.toNat) < fn0.code.length)
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (AVM.frameGet s.frame b).toNat =
      if cond then 1 else 0)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkBin op fn.numSlots.toNat a.toNat b.toNat,
        mkConstLo (fn.numSlots.toNat + 1) 1,
        mkBin opBxor fn.numSlots.toNat fn.numSlots.toNat (fn.numSlots.toNat + 1),
        mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))])
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s
      { s with pc := if !cond then tgt.toNat else s.pc + 1 }
      st [mkBin op fn.numSlots.toNat a.toNat b.toNat,
        mkConstLo (fn.numSlots.toNat + 1) 1,
        mkBin opBxor fn.numSlots.toNat fn.numSlots.toNat (fn.numSlots.toNat + 1),
        mkJnz fn.numSlots.toNat (nthNat pcOff (tgt.toNat - fn.entry.toNat))] ci := by
  let ns := fn.numSlots.toNat
  let mapTgt (t : UInt32) : Nat := nthNat pcOff (t.toNat - fn.entry.toNat)
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have ht1 : ns + 1 < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkBin op ns a.toNat b.toNat) := by
    simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkConstLo (ns + 1) 1) := by
    simpa using hslice 1 (by simp)
  have hi2 : getInstr? fn0.code (st.pc + 2) = some (mkBin opBxor ns ns (ns + 1)) := by
    simpa using hslice 2 (by simp)
  have hi3 : getInstr? fn0.code (st.pc + 3) = some (mkJnz ns (mapTgt tgt)) := by
    simpa using hslice 3 (by simp)
  have s0 := reach_bin hfn hi0 hop ht0 (by omega) (by omega)
  simp only [AVM.frameGet] at hev
  rw [hregs.2.2 a.toNat ha, hregs.2.2 b.toNat hb, u64_toNat_mod, u64_toNat_mod, hev] at s0
  let r1 := setNat st.regs ns (if cond then 1 else 0)
  have s1 : LqbReachIn m 1 { st with pc := st.pc + 1, regs := r1 }
      { st with pc := st.pc + 2, regs := setNat r1 (ns + 1) 1 } := by
    simpa [u32Mod, Nat.add_assoc] using
      reach_constLo (st := { st with pc := st.pc + 1, regs := r1 }) hfn hi1 ht1
  let r2 := setNat r1 (ns + 1) 1
  have s2 := reach_bin (st := { st with pc := st.pc + 2, regs := r2 }) hfn hi2 rfl ht0 ht0 ht1
  have hevx : evalBinOp opBxor (nthNat r2 ns % u64Mod) (nthNat r2 (ns + 1) % u64Mod) =
      if !cond then 1 else 0 := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega : ns + 1 ≠ ns), nthNat_setNat_eq _ _ _ (by omega),
      nthNat_setNat_eq _ _ _ (by simp [r1, setNat_length]; omega)]
    cases cond <;> decide
  rw [hevx] at s2
  let r3 := setNat r2 ns (if !cond then 1 else 0)
  have s3 := reach_jnz_branch (st := { st with pc := st.pc + 3, regs := r3 }) hfn hi3 ht0 htgt_lt
  have hrt0 : nthNat r3 ns % u64Mod = if !cond then 1 else 0 := by
    rw [nthNat_setNat_eq _ _ _ (by simp [r2, r1, setNat_length]; omega)]
    cases cond <;> decide
  rw [hrt0] at s3
  have hrr := regsRel_set_scratch (regsRel_set_scratch (regsRel_set_scratch hregs
    (Nat.le_refl ns) (v := if cond then 1 else 0))
    (by omega : ns ≤ ns + 1) (v := 1))
    (Nat.le_refl ns) (v := if !cond then 1 else 0)
  cases hcond : cond
  · simp only [hcond, Bool.not_false, ↓reduceIte] at s3 ⊢
    exact ⟨4, r3, st.mem, mapTgt tgt,
      by simpa [Nat.add_assoc] using ((s0.trans s1).trans s2).trans s3,
      hrr, hmem, rfl, rfl, .inr ⟨htlo, hthi, rfl⟩⟩
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at s3 ⊢
    exact ⟨4, r3, st.mem, st.pc + 4,
      by simpa [Nat.add_assoc] using ((s0.trans s1).trans s2).trans s3,
      hrr, hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem coreSim_shifti64 {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s s' : AVM.State} {st : ExecState} {ci : CoreOp}
    {op : Nat} {d a : Slot} {amt : UInt8} {v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .binOp)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat (amt.toNat % 64),
        mkBin op d.toNat a.toNat fn.numSlots.toNat])
    (hev : evalBinOp op (AVM.frameGet s.frame a).toNat (amt.toNat % 64) = v.toNat)
    (hs' : s' = { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v })
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s s' st
      [mkConstLo fn.numSlots.toNat (amt.toNat % 64),
        mkBin op d.toNat a.toNat fn.numSlots.toNat] ci := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  subst hs'
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns (amt.toNat % 64)) := by
    simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin op d.toNat a.toNat ns) := by
    simpa using hslice 1 (by simp)
  have s1 : LqbReachIn m 1 st
      { st with pc := st.pc + 1, regs := setNat st.regs ns (amt.toNat % 64) } := by
    have hm : (amt.toNat % 64) % u32Mod = amt.toNat % 64 :=
      Nat.mod_eq_of_lt (by unfold u32Mod; omega)
    simpa [hm] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns (amt.toNat % 64)
  have s2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 hop (by omega) (by omega) ht0
  have hev' : evalBinOp op (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) = v.toNat := by
    simp only [AVM.frameGet] at hev
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega),
      Nat.mod_eq_of_lt (by unfold u64Mod; omega : amt.toNat % 64 < u64Mod), hev]
  rw [hev'] at s2
  exact ⟨2, _, st.mem, st.pc + 2, by simpa [Nat.add_assoc] using s1.trans s2,
    regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl ns) (v := amt.toNat % 64)) hd v,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem coreSim_load {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {ci : CoreOp}
    {op bytes : Nat} {d b : Slot} {disp mask v : UInt64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .load) (hbw : memOpWidth op = bytes)
    (hbw_pos : 1 ≤ bytes) (hbw_le : bytes ≤ 8) (hmask : mask.toNat = 256 ^ bytes - 1)
    (hd : d.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc (emitLoadDisp op d.toNat b.toNat fn.numSlots.toNat disp))
    (hld : AVM.memLoad s.mem bytes false (AVM.frameGet s.frame b + disp) mask = some v)
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }
      st (emitLoadDisp op d.toNat b.toNat fn.numSlots.toNat disp) ci := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  obtain ⟨lr', hreach, hlrlen, hdst, hoth⟩ :=
    reach_load_disp hfn hop hbw hbw_pos hbw_le hmask hslice (by omega) (by omega)
      (by omega) (by omega) hrlen hmem (hregs.2.2 b.toNat hb) hld
  refine ⟨_, lr', st.mem, _, hreach,
    ⟨by simp [AVM.frameSet, hregs.1], by omega, fun i hi => ?_⟩,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩
  by_cases hid : i = d.toNat
  · subst hid; rw [hdst]
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, hregs.1, hi]
  · rw [hoth i hid (by omega), hregs.2.2 i hi]
    simp [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hid)]

private theorem coreSim_store {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {ci : CoreOp}
    {op bytes : Nat} {v b : Slot} {disp : UInt64} {m' : Mem 64}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hop : opKind op = .store) (hbw : memOpWidth op = bytes)
    (hbw_pos : 1 ≤ bytes) (hbw_le : bytes ≤ 8)
    (hv : v.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc (emitStoreDisp op v.toNat b.toNat fn.numSlots.toNat disp))
    (hst : AVM.memStore s.mem bytes (AVM.frameGet s.frame b + disp)
      (AVM.frameGet s.frame v) = some m')
    (hnt : Instr.isTerminator (.core ci) = false) :
    CoreSimPost m fn pcOff s { s with pc := s.pc + 1, mem := m' }
      st (emitStoreDisp op v.toNat b.toNat fn.numSlots.toNat disp) ci := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  obtain ⟨lr', hreach, hlrlen, hmem', hoth⟩ :=
    reach_store_disp hfn hop hbw hbw_pos hbw_le hslice (by omega) (by omega)
      (by omega) (by omega) (by omega) hrlen hmem
      (hregs.2.2 v.toNat hv) (hregs.2.2 b.toNat hb) hst
  exact ⟨_, lr', _, _, hreach,
    ⟨hregs.1, by omega, fun i hi => by rw [hoth i (by omega)]; exact hregs.2.2 i hi⟩,
    hmem', rfl, rfl, .inl ⟨rfl, rfl, hnt⟩⟩

private theorem coreSim_not {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat 0xFFFFFFFF, mkConstHi fn.numSlots.toNat 0xFFFFFFFF,
        mkBin opBxor d.toNat a.toNat fn.numSlots.toNat]) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (~~~ AVM.frameGet s.frame a) }
      st [mkConstLo fn.numSlots.toNat 0xFFFFFFFF, mkConstHi fn.numSlots.toNat 0xFFFFFFFF,
        mkBin opBxor d.toNat a.toNat fn.numSlots.toNat] (.not d a) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have hff : emitConst64 ns RB64.mask64 = [mkConstLo ns 0xFFFFFFFF, mkConstHi ns 0xFFFFFFFF] := by
    simp [emitConst64, RB64.mask64, u32Mod]
  have hch : [mkConstLo ns 0xFFFFFFFF, mkConstHi ns 0xFFFFFFFF,
      mkBin opBxor d.toNat a.toNat ns] =
      emitConst64 ns RB64.mask64 ++ [mkBin opBxor d.toNat a.toNat ns] := by rw [hff]; rfl
  rw [hch] at hslice
  obtain ⟨hsl1, hsl2⟩ := lqbSliceAt_drop hslice
  have s1 := reach_emitConst64 (dst := ns) (v := RB64.mask64) hfn hsl1 ht0 hrlen
  let r1 := setNat st.regs ns RB64.mask64.toNat
  have hi2 : getInstr? fn0.code (st.pc + (emitConst64 ns RB64.mask64).length) =
      some (mkBin opBxor d.toNat a.toNat ns) := by simpa using hsl2 0 (by simp)
  have s2 := reach_bin
    (st := { st with pc := st.pc + (emitConst64 ns RB64.mask64).length, regs := r1 })
    hfn hi2 rfl (by omega) (by omega) ht0
  have hev : evalBinOp opBxor (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      (~~~ AVM.frameGet s.frame a).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega), u64_toNat_mod]
    have hcomp : AVM.frameGet s.frame a ^^^ RB64.mask64 = ~~~ AVM.frameGet s.frame a := by
      apply UInt64.toBitVec_inj.mp
      change (AVM.frameGet s.frame a).toBitVec ^^^ BitVec.allOnes 64 =
        ~~~ (AVM.frameGet s.frame a).toBitVec
      exact BitVec.xor_allOnes
    unfold evalBinOp; rw [← hcomp]
    change ((AVM.frameGet s.frame a).toNat ^^^ RB64.mask64.toNat) % u64Mod = _
    rw [← UInt64.toNat_xor, u64_toNat_mod]
  rw [hev] at s2
  exact ⟨3, _, st.mem, st.pc + 3, by simpa [hff, Nat.add_assoc] using s1.trans s2,
    regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl ns) (v := RB64.mask64.toNat)) hd _,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

private theorem coreSim_zextw {m : FlatMod0} {fn : RB64.FnInfo} {fn0 : FlatFn0}
    {pcOff : List Nat} {s : AVM.State} {st : ExecState} {d a : Slot}
    (hfn : getFn? m.fns st.fnIdx = some fn0)
    (hr : fn0.numRegs = fn.numSlots.toNat + 3)
    (hregs : RegsRel fn.numSlots.toNat s.frame st.regs)
    (hmem : MemRel st.mem s.mem)
    (hd : d.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hslice : LqbSliceAt fn0.code st.pc
      [mkConstLo fn.numSlots.toNat 0xFFFFFFFF, mkBin opBand d.toNat a.toNat fn.numSlots.toNat]) :
    CoreSimPost m fn pcOff s
      { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (RB64.zext32 (AVM.frameGet s.frame a)) }
      st [mkConstLo fn.numSlots.toNat 0xFFFFFFFF, mkBin opBand d.toNat a.toNat fn.numSlots.toNat]
      (.zextw d a) := by
  let ns := fn.numSlots.toNat
  have hrlen : st.regs.length = fn0.numRegs := by rw [hregs.2.1, hr]
  have ht0 : ns < fn0.numRegs := by omega
  have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 0xFFFFFFFF) := by
    simpa using hslice 0 (by simp)
  have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opBand d.toNat a.toNat ns) := by
    simpa using hslice 1 (by simp)
  have s1 : LqbReachIn m 1 st
      { st with pc := st.pc + 1, regs := setNat st.regs ns 0xFFFFFFFF } := by
    simpa [u32Mod] using reach_constLo hfn hi0 ht0
  let r1 := setNat st.regs ns 0xFFFFFFFF
  have s2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
    hfn hi1 rfl (by omega) (by omega) ht0
  have hev : evalBinOp opBand (nthNat r1 a.toNat % u64Mod) (nthNat r1 ns % u64Mod) =
      (RB64.zext32 (AVM.frameGet s.frame a)).toNat := by
    rw [nthNat_setNat_ne _ _ _ _ (by omega), hregs.2.2 a.toNat ha, u64_toNat_mod,
      nthNat_setNat_eq _ _ _ (by omega)]
    have hm : (0xFFFFFFFF : Nat) % u64Mod = mask32.toNat := by decide
    rw [hm]; unfold evalBinOp RB64.zext32
    change ((AVM.frameGet s.frame a).toNat &&& mask32.toNat) % u64Mod = _
    rw [← UInt64.toNat_and, u64_toNat_mod]
  rw [hev] at s2
  exact ⟨2, _, st.mem, st.pc + 2, by simpa [Nat.add_assoc] using s1.trans s2,
    regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 0xFFFFFFFF)) hd _,
    hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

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
  have ht0 : ns < fn0.numRegs := by omega
  cases ci with
  | add d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by simp [evalBinOp, UInt64.toNat_add, u64Mod]) hexec.symm rfl
  | sub d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (sub64_eq_u64 _ _) hexec.symm rfl
  | mul d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by simp [evalBinOp, UInt64.toNat_mul, u64Mod]) hexec.symm rfl
  | and d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by unfold evalBinOp; change (_ &&& _) % u64Mod = _
          rw [← UInt64.toNat_and, u64_toNat_mod]) hexec.symm rfl
  | or d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by unfold evalBinOp; change (_ ||| _) % u64Mod = _
          rw [← UInt64.toNat_or, u64_toNat_mod]) hexec.symm rfl
  | xor d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by unfold evalBinOp; change (_ ^^^ _) % u64Mod = _
          rw [← UInt64.toNat_xor, u64_toNat_mod]) hexec.symm rfl
  | sll d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (shl_eq_u64 _ _) hexec.symm rfl
  | srl d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (lshr_eq_u64 _ _) hexec.symm rfl
  | sra d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (ashr64_eq_evalSra64 _ _) hexec.symm rfl
  | addzw d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_binZw hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by simp [evalBinOp, UInt64.toNat_add, u64Mod]) hexec.symm rfl
  | subzw d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_binZw hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (sub64_eq_u64 _ _) hexec.symm rfl
  | mulzw d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_binZw hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by simp [evalBinOp, UInt64.toNat_mul, u64Mod]) hexec.symm rfl
  | sllzw d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_sllzw hfn hr hregs hmem hwf.1.1 hwf.1.2 hwf.2 hslice
  | srlzw d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_srlzw hfn hr hregs hmem hwf.1.1 hwf.1.2 hwf.2 hslice
  | srazw d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_srazw hfn hr hregs hmem hwf.1.1 hwf.1.2 hwf.2 hslice
  | addi d a imm =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_binImm hfn hr hregs hmem rfl hwf.1 hwf.2 hslice
      (by simp [evalBinOp, UInt64.toNat_add, u64Mod]) hexec.symm rfl
  | andi d a imm =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_binImm hfn hr hregs hmem rfl hwf.1 hwf.2 hslice
      (by unfold evalBinOp; change (_ &&& _) % u64Mod = _
          rw [← UInt64.toNat_and, u64_toNat_mod]) hexec.symm rfl
  | ori d a imm =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_binImm hfn hr hregs hmem rfl hwf.1 hwf.2 hslice
      (by unfold evalBinOp; change (_ ||| _) % u64Mod = _
          rw [← UInt64.toNat_or, u64_toNat_mod]) hexec.symm rfl
  | xori d a imm =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_binImm hfn hr hregs hmem rfl hwf.1 hwf.2 hslice
      (by unfold evalBinOp; change (_ ^^^ _) % u64Mod = _
          rw [← UInt64.toNat_xor, u64_toNat_mod]) hexec.symm rfl
  | addizw d a imm =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_addizw hfn hr hregs hmem hwf.1 hwf.2 hslice
  | sllizw d a amt =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_sllizw hfn hr hregs hmem hwf.1.1 hwf.1.2 hslice
  | sraiw d a amt =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_sraiw hfn hr hregs hmem hwf.1.1 hwf.1.2 hslice
  | slli d a amt =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_shifti64 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hslice
      (by
        have h63 := u8_and63_toUInt64_toNat amt
        simp only [evalBinOp, UInt64.toNat_shiftLeft, h63,
          Nat.mod_eq_of_lt (by omega : amt.toNat % 64 < 64)]; rfl)
      hexec.symm rfl
  | srli d a amt =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_shifti64 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hslice
      (by
        have h63 := u8_and63_toUInt64_toNat amt
        unfold evalBinOp
        change ((AVM.frameGet s.frame a).toNat % u64Mod) >>> ((amt.toNat % 64) % 64) = _
        rw [u64_toNat_mod, Nat.mod_mod, UInt64.toNat_shiftRight, h63, Nat.mod_mod])
      hexec.symm rfl
  | srai d a amt =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_shifti64 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hslice
      (by
        have h63 := u8_and63_toUInt64_toNat amt
        have h63_and : ((amt &&& 63).toUInt64 &&& 63) = (amt &&& 63).toUInt64 := by
          apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and, h63]
          change (amt.toNat % 64) &&& (2 ^ 6 - 1) = amt.toNat % 64
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
        rw [← h63]; change ashr64 _ _ = _
        rw [ashr64_eq_evalSra64, evalSra64, evalSrai64, h63_and])
      hexec.symm rfl
  | mov d a =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have hi0 : getInstr? fn0.code st.pc = some (mkMov d.toNat a.toNat) := by
      simpa using hslice 0 (by simp)
    have s1 := reach_mov hfn hi0 (by omega) (by omega)
    rw [hregs.2.2 a.toNat hwf.2, u64_toNat_mod] at s1
    exact ⟨1, _, st.mem, st.pc + 1, s1, regsRel_set_slot hregs hwf.1 _,
      hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | movi d imm =>
    simp only [CoreOp.wf, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have s1 := reach_emitConst64 (dst := d.toNat) (v := imm) hfn hslice (by omega) hrlen
    exact ⟨_, _, st.mem, _, s1, regsRel_set_slot hregs hwf imm,
      hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | neg d a =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have hi0 : getInstr? fn0.code st.pc = some (mkConstLo ns 0) := by
      simpa using hslice 0 (by simp)
    have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkBin opSub d.toNat ns a.toNat) := by
      simpa using hslice 1 (by simp)
    have s1 : LqbReachIn m 1 st { st with pc := st.pc + 1, regs := setNat st.regs ns 0 } := by
      simpa [u32Mod] using reach_constLo hfn hi0 ht0
    let r1 := setNat st.regs ns 0
    have s2 := reach_bin (st := { st with pc := st.pc + 1, regs := r1 })
      hfn hi1 rfl (by omega) ht0 (by omega)
    have hev : evalBinOp opSub (nthNat r1 ns % u64Mod) (nthNat r1 a.toNat % u64Mod) =
        ((0 : UInt64) - AVM.frameGet s.frame a).toNat := by
      rw [nthNat_setNat_eq _ _ _ (by omega), nthNat_setNat_ne _ _ _ _ (by omega),
        hregs.2.2 a.toNat hwf.2, u64_toNat_mod]
      exact sub64_eq_u64 0 _
    rw [hev] at s2
    exact ⟨2, _, st.mem, st.pc + 2, by simpa [Nat.add_assoc] using s1.trans s2,
      regsRel_set_slot (regsRel_set_scratch hregs (Nat.le_refl ns) (v := 0)) hwf.1 _,
      hmem, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | not d a =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_not hfn hr hregs hmem hwf.1 hwf.2 hslice
  | sextb d a =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_sext (sh := 56) hfn hr hregs hmem hwf.1 hwf.2 (by decide) hslice rfl
  | sexth d a =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_sext (sh := 48) hfn hr hregs hmem hwf.1 hwf.2 (by decide) hslice rfl
  | sextw d a =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_sext (sh := 32) hfn hr hregs hmem hwf.1 hwf.2 (by decide) hslice rfl
  | zextw d a =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_zextw hfn hr hregs hmem hwf.1 hwf.2 hslice
  | udivt d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    split at hexec; · cases hexec
    rename_i hbnz; cases hexec; cases hl
    have hne : AVM.frameGet s.frame b ≠ 0 := fun hz => hbnz (by simp [hz])
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by simp only [evalBinOp, u64_ne_zero_beq_false hne, Bool.false_eq_true, ↓reduceIte]
          rw [← UInt64.toNat_div]) rfl rfl
  | uremt d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    split at hexec; · cases hexec
    rename_i hbnz; cases hexec; cases hl
    have hne : AVM.frameGet s.frame b ≠ 0 := fun hz => hbnz (by simp [hz])
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by simp only [evalBinOp, u64_ne_zero_beq_false hne, Bool.false_eq_true, ↓reduceIte]
          rw [← UInt64.toNat_mod]) rfl rfl
  | udivz d a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; cases hl
    exact coreSim_bin1 hfn hr hregs hmem rfl hwf.1.1 hwf.1.2 hwf.2 hslice
      (by
        simp only [evalBinOp]
        by_cases h0 : AVM.frameGet s.frame b = 0
        · simp [h0]
        · have hbf : (AVM.frameGet s.frame b == 0) = false := beq_false_of_ne h0
          simp only [hbf, u64_ne_zero_beq_false h0, Bool.false_eq_true, ↓reduceIte]
          rw [← UInt64.toNat_div])
      hexec.symm rfl
  | lbu d b disp =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff with
    | none => rw [hld] at hexec; cases hexec
    | some v =>
      rw [hld] at hexec; cases hexec; cases hl
      exact coreSim_load hfn hr hregs hmem rfl rfl (by decide) (by decide) (by decide)
        hwf.1 hwf.2 hslice hld rfl
  | lwu d b disp =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    cases hld : AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 with
    | none => rw [hld] at hexec; cases hexec
    | some v =>
      rw [hld] at hexec; cases hexec; cases hl
      exact coreSim_load hfn hr hregs hmem rfl rfl (by decide) (by decide) (by decide)
        hwf.1 hwf.2 hslice hld rfl
  | ld d b disp =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    cases hld : AVM.memLoad s.mem 8 false (AVM.frameGet s.frame b + disp) RB64.mask64 with
    | none => rw [hld] at hexec; cases hexec
    | some v =>
      rw [hld] at hexec; cases hexec; cases hl
      exact coreSim_load hfn hr hregs hmem rfl rfl (by decide) (by decide) (by decide)
        hwf.1 hwf.2 hslice hld rfl
  | sb v b disp =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    cases hst : AVM.memStore s.mem 1 (AVM.frameGet s.frame b + disp)
        (AVM.frameGet s.frame v) with
    | none => rw [hst] at hexec; cases hexec
    | some m' =>
      rw [hst] at hexec; cases hexec; cases hl
      exact coreSim_store hfn hr hregs hmem rfl rfl (by decide) (by decide)
        hwf.1 hwf.2 hslice hst rfl
  | sw v b disp =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    cases hst : AVM.memStore s.mem 4 (AVM.frameGet s.frame b + disp)
        (AVM.frameGet s.frame v) with
    | none => rw [hst] at hexec; cases hexec
    | some m' =>
      rw [hst] at hexec; cases hexec; cases hl
      exact coreSim_store hfn hr hregs hmem rfl rfl (by decide) (by decide)
        hwf.1 hwf.2 hslice hst rfl
  | sd v b disp =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    unfold execCore at hexec; dsimp only at hexec
    cases hst : AVM.memStore s.mem 8 (AVM.frameGet s.frame b + disp)
        (AVM.frameGet s.frame v) with
    | none => rw [hst] at hexec; cases hexec
    | some m' =>
      rw [hst] at hexec; cases hexec; cases hl
      exact coreSim_store hfn hr hregs hmem rfl rfl (by decide) (by decide)
        hwf.1 hwf.2 hslice hst rfl
  | jmp tgt =>
    simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have hi0 : getInstr? fn0.code st.pc = some (mkJmp (mapTgt tgt)) := by
      simpa using hslice 0 (by simp)
    have hlt := htgt_lt tgt hwf.1 hwf.2
    have s1 : stepMod0 m st = .cont { st with pc := mapTgt tgt } := by
      rw [step_single_instr hfn hi0]
      simp [stepInstr, mkJmp, mkInstr0, show opKind opJmp = .jmp from rfl,
        Nat.ble_eq.mpr (show mapTgt tgt + 1 ≤ fn0.code.length by dsimp [mapTgt]; omega)]
    exact ⟨1, st.regs, st.mem, mapTgt tgt, LqbReachIn.single s1, hregs, hmem,
      rfl, rfl, .inr ⟨hwf.1, hwf.2, rfl⟩⟩
  | bnez c tgt =>
    simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hc, htlo, hthi⟩ := hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have hi0 : getInstr? fn0.code st.pc = some (mkJnz c.toNat (mapTgt tgt)) := by
      simpa using hslice 0 (by simp)
    have s1 := reach_jnz_branch hfn hi0 (by omega) (htgt_lt tgt htlo hthi)
    rw [hregs.2.2 c.toNat hc, u64_toNat_mod] at s1
    by_cases hcz : AVM.frameGet s.frame c = 0
    · have hcz' : s.frame.getD c.toNat 0 = 0 := hcz
      simp only [hcz', UInt64.toNat_zero, Nat.beq_eq, ↓reduceIte] at s1
      exact ⟨1, st.regs, st.mem, st.pc + 1, s1, hregs, hmem, rfl, rfl,
        .inl ⟨by simp [hcz], rfl, rfl⟩⟩
    · have hbf : Nat.beq (s.frame.getD c.toNat 0).toNat 0 = false := u64_ne_zero_beq_false hcz
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at s1
      exact ⟨1, st.regs, st.mem, mapTgt tgt, s1, hregs, hmem, rfl, rfl,
        .inr ⟨by simp [hcz, htlo], by simp [hcz, hthi], by simp [hcz, mapTgt]⟩⟩
  | beqz c tgt =>
    simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hc, htlo, hthi⟩ := hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_beqz hfn hr hregs hmem hc htlo hthi (htgt_lt tgt htlo hthi) hslice
  | beq a b tgt =>
    simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨ha, hb⟩, htlo, hthi⟩ := hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_br_pos (cond := AVM.frameGet s.frame a == AVM.frameGet s.frame b)
      hfn hr hregs hmem rfl ha hb htlo hthi (htgt_lt tgt htlo hthi)
      (by
        simp only [evalBinOp, u64_toNat_mod]
        by_cases h : AVM.frameGet s.frame a = AVM.frameGet s.frame b
        · simp [h]
        · simp [h, u64_ne_beq_false h])
      hslice rfl
  | bltu a b tgt =>
    simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨ha, hb⟩, htlo, hthi⟩ := hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have hbr := coreSim_br_pos (ci := .bltu a b tgt)
      (cond := decide (AVM.frameGet s.frame a < AVM.frameGet s.frame b))
      hfn hr hregs hmem rfl ha hb htlo hthi (htgt_lt tgt htlo hthi)
      (by
        simp only [evalBinOp, u64_toNat_mod]
        by_cases h : AVM.frameGet s.frame a < AVM.frameGet s.frame b
        · simp [h, u64_lt_ble_true h]
        · simp [h, u64_not_lt_ble_false h])
      hslice rfl
    simpa only [decide_eq_true_eq] using hbr
  | bne a b tgt =>
    simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨ha, hb⟩, htlo, hthi⟩ := hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have hbr := coreSim_br_neg (ci := .bne a b tgt)
      (cond := AVM.frameGet s.frame a == AVM.frameGet s.frame b)
      hfn hr hregs hmem rfl ha hb htlo hthi (htgt_lt tgt htlo hthi)
      (by
        simp only [evalBinOp, u64_toNat_mod]
        by_cases h : AVM.frameGet s.frame a = AVM.frameGet s.frame b
        · simp [h]
        · simp [h, u64_ne_beq_false h])
      hslice rfl
    simpa only [bne] using hbr
  | bgeu a b tgt =>
    simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨ha, hb⟩, htlo, hthi⟩ := hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    have hbr := coreSim_br_neg (ci := .bgeu a b tgt)
      (cond := decide (AVM.frameGet s.frame a < AVM.frameGet s.frame b))
      hfn hr hregs hmem rfl ha hb htlo hthi (htgt_lt tgt htlo hthi)
      (by
        simp only [evalBinOp, u64_toNat_mod]
        by_cases h : AVM.frameGet s.frame a < AVM.frameGet s.frame b
        · simp [h, u64_lt_ble_true h]
        · simp [h, u64_not_lt_ble_false h])
      hslice rfl
    have hconv : (!decide (AVM.frameGet s.frame a < AVM.frameGet s.frame b)) =
        decide (AVM.frameGet s.frame a ≥ AVM.frameGet s.frame b) := by
      have hiff : (AVM.frameGet s.frame a ≥ AVM.frameGet s.frame b) ↔
          ¬ (AVM.frameGet s.frame a < AVM.frameGet s.frame b) := by
        change (AVM.frameGet s.frame b).toNat ≤ (AVM.frameGet s.frame a).toNat ↔
          ¬ ((AVM.frameGet s.frame a).toNat < (AVM.frameGet s.frame b).toNat)
        omega
      by_cases h : AVM.frameGet s.frame a < AVM.frameGet s.frame b <;> simp [h, hiff]
    simpa only [hconv, decide_eq_true_eq] using hbr
  | select d c a b =>
    simp only [CoreOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨hd, hc⟩, ha⟩, hb⟩ := hwf
    simp only [execCore, AVM.StepResult.next.injEq] at hexec; subst hexec; cases hl
    exact coreSim_select hfn hr hregs hmem hd hc ha hb hslice
  | bcall _ _ _ | bret _ => exact False.elim hnocall
  | trap => cases hexec
  | rol _ _ _ | ror _ _ _ | rori _ _ _ | clz _ _ | ctz _ _ | cpop _ _ | rev8 _ _
  | sdivt _ _ _ _ | sremt _ _ _ _ | sdivz _ _ _ _ | lhu _ _ _ | sh _ _ _
  | addc _ _ _ _ _ | subb _ _ _ _ _ | umulw _ _ _ _ | bcallt _ _ _ _ _ _
  | bcalli _ _ _ _ _ | stackAddr _ _ | roAddr _ _ => cases hl

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
