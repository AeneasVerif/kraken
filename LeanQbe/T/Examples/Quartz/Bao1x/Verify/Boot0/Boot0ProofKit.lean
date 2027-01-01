/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Regs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0VerifierCore
import LeanQbe.T.OpsLemmas

/-! # Shared Machine-Code Proof, Memory, MMIO-Log, & Loop Automation Kit (`Boot0ProofKit`)
Strictly `<= std3`, zero `sorry`/`native_decide`/`bv_decide`, zero `cases r <;> cases r'`:
1. `MmioByteSteps` determinism, elimination, transitivity, & log-suffix framing.
2. `evalEffectsMmio` elimination & `boot0Step_of_eval(_gen)`.
3. PC/address arithmetic, `RegFile` (`Kraken.RISCV.Regs`), & `SymRegs` helpers.
4. `SramMapped`, `memLoad{U8,U32,Sig64,Pk32}`, `MemReadsBytes`, `sram_storeInt_preserves_layout`.
5. `checkSubseq`, `sublist_of_checkSubseq`, `HasOrderedMmio.of_segments`.
6. `symExecSteps_run`, `symExecSteps_run_empty`, `symExecSteps_run_pfx`.
7. Loop combinators: `boot0_countdown_loop`, `boot0_mmio_(masked_)poll_loop`,
   `boot0_mem_stride_loop`. -/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open Kraken.RISCV
@[expose] public section

/-! ## 1. `MmioByteSteps` Determinism, Elimination, & Log-Suffix Framing -/

theorem MmioByteSteps.deterministic {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {env : MmioEnv cfg.bits} :
    ∀ {n : Nat} {s s1 s2 : MmioState cfg.bits},
      MmioByteSteps cfg img baseAddr env n s s1 →
      MmioByteSteps cfg img baseAddr env n s s2 → s1 = s2
  | 0, _, _, _, .refl _, .refl _ => rfl
  | _ + 1, _, _, _, .step h1 r1, .step h2 r2 => by
    have heq := MmioByteStep.deterministic h1 h2; subst heq; exact MmioByteSteps.deterministic r1 r2
theorem mmioSteps_zero_eq {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {s s' : MmioState cfg.bits}
    (h : MmioByteSteps cfg img baseAddr env 0 s s') : s' = s := by cases h; rfl
theorem mmioSteps_succ_elim {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {n : Nat} {s s' : MmioState cfg.bits}
    (h : MmioByteSteps cfg img baseAddr env (n + 1) s s') :
    ∃ s1, MmioByteStep cfg img baseAddr env s s1 ∧ MmioByteSteps cfg img baseAddr env n s1 s' := by
  cases h with | step h1 hrest => exact ⟨_, h1, hrest⟩
theorem boot0Steps_trans {env : MmioEnv 32} {n m : Nat} {s0 s1 s2 : MmioState 32}
    (h1 : Boot0Steps env n s0 s1) (h2 : Boot0Steps env m s1 s2) :
    Boot0Steps env (n + m) s0 s2 := MmioByteSteps.trans h1 h2
theorem evalEffectsMmio_append_log {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log sfx : List (MmioEvent w)) (e : Effects w)
    (uCause : Nat := 4) {s' : MachineState w} {log' : List (MmioEvent w)}
    (h : evalEffectsMmio priv env orig tick log e uCause = some (s', log')) :
    evalEffectsMmio priv env orig tick (log ++ sfx) e uCause = some (s', log' ++ sfx) := by
  induction e generalizing log with
  | done s =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, congrArg (· ++ sfx) h.2⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () log h
  | nonmem_load _ _ _ _ ih => exact ih _ _ (_ :: log) h
  | nonmem_store _ _ _ _ ih => exact ih _ (_ :: log) h
  | unimplemented _ =>
    cases priv with
    | U => simp [evalEffectsMmio] at h
    | M =>
      dsimp only [evalEffectsMmio] at h ⊢
      split at h
      · cases h
      · rename_i hne
        injection h with hp; injection hp with h1 h2
        simp only [hne, Bool.false_eq_true, ↓reduceIte, h1, h2]
  | gp_unaligned _ _ =>
    cases priv with
    | U => simp [evalEffectsMmio] at h
    | M =>
      simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact ⟨h.1, congrArg (· ++ sfx) h.2⟩
  | divide_error | unaligned_sp _ | nonmem_rmw _ _ _ _ _ _ | undefined _ =>
    simp [evalEffectsMmio] at h
theorem mmioByteStep_append_log {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {s s' : MmioState cfg.bits} (sfx : List (MmioEvent cfg.bits))
    (h : MmioByteStep cfg img baseAddr env s s') :
    MmioByteStep cfg img baseAddr env
      { s with mmioLog := s.mmioLog ++ sfx } { s' with mmioLog := s'.mmioLog ++ sfx } := by
  rcases h with ⟨hIn, hEval⟩; refine ⟨hIn, ?_⟩; dsimp only at hEval ⊢
  split at hEval
  · rename_i res heq
    rw [evalEffectsMmio_append_log cfg.priv env _ s.tick s.mmioLog sfx _ _ heq]
    subst hEval; rfl
  · exact False.elim hEval
theorem mmioByteSteps_append_log {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {env : MmioEnv cfg.bits} {n : Nat} {s s' : MmioState cfg.bits}
    (sfx : List (MmioEvent cfg.bits)) (h : MmioByteSteps cfg img baseAddr env n s s') :
    MmioByteSteps cfg img baseAddr env n
      { s with mmioLog := s.mmioLog ++ sfx } { s' with mmioLog := s'.mmioLog ++ sfx } := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (mmioByteStep_append_log sfx hs) ih

/-! ## 2. `boot0Step_of_eval`, PC, `Int64`, & `RegFile` / `SymRegs` Helpers -/

theorem pc64_add_int64 (a : BitVec 32) (imm : Int64) :
    (pc64 a + imm).toBitVec.setWidth 32 = a + imm.toBitVec.setWidth 32 :=
  pc64_add_int64_setWidth32 a imm
theorem isAligned_w32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq; simpa [BitVec.extractLsb'] using h
theorem boot0Step_of_eval_gen (img : ByteArray) {env : MmioEnv 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {ins : Instr} {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hPc : st.mach.pc = pc64 pc) (hIn : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ins .done)
    (hEval : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, pc64 pc⟩
      st.tick st.mmioLog (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause = some (mach', log')) :
    MmioByteStep bao1xCfg img BOOT0_START env st
      { mach := mach', mmioLog := log', tick := st.tick + 1 } := by
  refine ⟨by rw [hPc]; exact hIn, ?_⟩; dsimp only; rw [hPc, hStepB, hEval]
theorem boot0Step_of_eval {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {ins : Instr} {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hPc : st.mach.pc = pc64 pc) (hDec : boot0FetchDecode pc = some (sz, ins))
    (hEval : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, pc64 pc⟩
      st.tick st.mmioLog (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause = some (mach', log')) :
    Boot0Step env st { mach := mach', mmioLog := log', tick := st.tick + 1 } :=
  boot0Step_of_eval_gen bao1xBoot0Bytes hPc (pcInImage_of_boot0FetchDecode hDec)
    (stepB_of_boot0FetchDecode hDec) hEval
theorem int64_neg_ofNat_setWidth32 (k : Nat) :
    (-(Int64.ofNat k)).toBitVec.setWidth 32 = -(BitVec.ofNat 32 k) := by
  have hSum : (-(Int64.ofNat k)).toBitVec + (Int64.ofNat k).toBitVec = 0#64 := by
    rw [Int64.toBitVec_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
  have hOf : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd k (by decide : 2 ^ 32 ∣ 2 ^ 64)
  have hDist : ((-(Int64.ofNat k)).toBitVec + (Int64.ofNat k).toBitVec).setWidth 32 =
      (-(Int64.ofNat k)).toBitVec.setWidth 32 + BitVec.ofNat 32 k := by
    rw [← hOf]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod]
  have hZero : (-(Int64.ofNat k)).toBitVec.setWidth 32 + BitVec.ofNat 32 k = 0#32 := by
    rw [← hDist, hSum]; rfl
  calc (-(Int64.ofNat k)).toBitVec.setWidth 32
      = ((-(Int64.ofNat k)).toBitVec.setWidth 32 + BitVec.ofNat 32 k) + -(BitVec.ofNat 32 k) := by
          rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
    _ = -(BitVec.ofNat 32 k) := by rw [hZero, BitVec.zero_add]
theorem int64_neg1_setWidth32 : (-1 : Int64).toBitVec.setWidth 32 = -(1#32) :=
  int64_neg_ofNat_setWidth32 1
theorem bv32_add_neg1_succ (r : Nat) :
    BitVec.ofNat 32 (r + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 r := by
  rw [int64_neg1_setWidth32, BitVec.ofNat_add, BitVec.add_assoc]
  have h1 : BitVec.ofNat 32 1 + -(1#32) = 0#32 := by
    change 1#32 + -(1#32) = 0#32; rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
  rw [h1, BitVec.add_zero]
theorem regFile_get_x0 (rf : RegFile 32) : rf.get .x0 = 0#32 := RegFile.get_x0 rf
theorem regFile_set_x0 (rf : RegFile 32) (v : BitVec 32) : rf.set .x0 v = rf := RegFile.set_x0 rf v
theorem regFile_get_set_same (rf : RegFile 32) {r : Reg} (hr : r ≠ .x0) (v : BitVec 32) :
    (rf.set r v).get r = v := RegFile.get_set_same rf hr v
theorem regFile_get_set_of_ne (rf : RegFile 32) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : BitVec 32) :
    (rf.set r1 v).get r2 = rf.get r2 := RegFile.get_set_of_ne rf hne v
theorem symRegs_set_agrees_val {sr : SymRegs} {rf : RegFile 32}
    (hA : sr.agrees rf) (r : Reg) (v : BitVec 32) (hr : rf.get r = v) :
    (sr.set r (some v)).agrees rf := by
  intro r' x hget; unfold SymRegs.get SymRegs.set at hget
  by_cases h0 : r' = .x0
  · subst h0; simp only [↓reduceIte, Option.some.injEq] at hget; subst hget; rfl
  · simp only [h0, ↓reduceIte] at hget
    by_cases hr0 : r = .x0
    · subst hr0; simp only [↓reduceIte] at hget
      exact hA r' x (by unfold SymRegs.get; simp [h0, hget])
    · simp only [hr0, ↓reduceIte] at hget
      by_cases heq : r' = r
      · subst heq; simp only [↓reduceIte, Option.some.injEq] at hget; subst hget; exact hr
      · simp only [heq, ↓reduceIte] at hget; exact hA r' x (by unfold SymRegs.get; simp [h0, hget])
theorem symRegs_get_set_same (sr : SymRegs) (r : Reg) (v : Option (BitVec 32)) (h0 : r ≠ .x0) :
    (sr.set r v).get r = v := by unfold SymRegs.get SymRegs.set; simp [h0]
theorem symRegs_get_set_ne (sr : SymRegs) (r r' : Reg) (v : Option (BitVec 32)) (hne : r' ≠ r) :
    (sr.set r v).get r' = sr.get r' := by
  unfold SymRegs.get SymRegs.set
  by_cases h0 : r' = .x0
  · simp [h0]
  · by_cases hr0 : r = .x0 <;> simp [h0, hr0, hne]
theorem symRegs_get_x0 (sr : SymRegs) : sr.get .x0 = some 0#32 := rfl
theorem symRegs_set_x0 (sr : SymRegs) (v : Option (BitVec 32)) : sr.set .x0 v = sr := rfl

/-! ## 4. SRAM & Memory Predicates (`SramMapped`, `memLoad*`, `MemReadsBytes`) -/

def SramMapped (dmem : Mem 32) : Prop :=
  ∀ addr : BitVec 32, SRAM_BASE.toNat ≤ addr.toNat → addr.toNat < SRAM_TOP.toNat →
    ∃ b : UInt8, dmem.get? addr = some b
def InSramSpan (addr : BitVec 32) (n : Nat) : Prop :=
  SRAM_BASE.toNat ≤ addr.toNat ∧ addr.toNat + n ≤ SRAM_TOP.toNat
def inSramSpanBool (addr : BitVec 32) (n : Nat) : Bool :=
  decide (SRAM_BASE.toNat ≤ addr.toNat ∧ addr.toNat + n ≤ SRAM_TOP.toNat)
def memLoadU8 (dmem : Mem 32) (addr : BitVec 32) (b : BitVec 8) : Prop :=
  Mem.loadInt dmem addr 1 = some (b.toNat : Int)
def memLoadU32 (dmem : Mem 32) (addr : BitVec 32) (v : BitVec 32) : Prop :=
  Mem.loadInt dmem addr 4 = some (v.toNat : Int)
def memLoadSig64 (dmem : Mem 32) (base : BitVec 32) (sig : BitVec 512) : Prop :=
  ∀ i < 64, memLoadU8 dmem (base + BitVec.ofNat 32 i) (sig.extractLsb' (8 * i) 8)
def memLoadPk32 (dmem : Mem 32) (base : BitVec 32) (pk : BitVec 256) : Prop :=
  ∀ i < 32, memLoadU8 dmem (base + BitVec.ofNat 32 i) (pk.extractLsb' (8 * i) 8)
def MemReadsBytes (dmem : Mem 32) (base : BitVec 32) (bs : List UInt8) : Prop :=
  ∀ i < bs.length,
    Mem.loadInt dmem (base + BitVec.ofNat 32 i) 1 = some ((bs.getD i 0).toNat : Int)
theorem bv32_add_ofNat_toNat {a : BitVec 32} {i : Nat} (hNW : a.toNat + i < 2 ^ 32) :
    (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
    Nat.mod_eq_of_lt hNW]
theorem sram_top_lt_pow32 : SRAM_TOP.toNat < 2 ^ 32 := by decide
theorem sram_disjoint_m0_m1 {addr : BitVec 32}
    (hLo : SRAM_BASE.toNat ≤ addr.toNat) (hHi : addr.toNat < SRAM_TOP.toNat) :
    ¬(boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) := by
  have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hHi4 : addr.extractLsb' 28 4 = 0x6#4 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat]
    change (addr.toNat >>> 28) % 16 = 6; omega
  unfold boot0Aperture; rw [hHi4]; decide

theorem sram_loadInt_isSome {dmem : Mem 32} (hSram : SramMapped dmem)
    {addr : BitVec 32} {n : Nat} (hSpan : InSramSpan addr n) :
    ∃ v : Int, Mem.loadInt dmem addr n = some v := by
  have hGen : ∀ (xs : List Nat),
      (∀ i ∈ xs, ∃ b : UInt8, dmem.get? (addr + BitVec.ofNat 32 i) = some b) →
      ∃ bs : List UInt8, (xs.map (fun i => dmem.get? (addr + BitVec.ofNat 32 i))).mapM id =
        some bs := by
    intro xs hxs; induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x rest ih =>
      obtain ⟨b, hb⟩ := hxs x (List.mem_cons_self ..)
      obtain ⟨bs, hbs⟩ := ih (fun i hi => hxs i (List.mem_cons_of_mem x hi))
      refine ⟨b :: bs, ?_⟩
      simp only [List.map_cons, List.mapM_cons, id_eq, hb, Option.bind_eq_bind, Option.bind_some]
      rw [hbs]; rfl
  obtain ⟨bs, hbs⟩ := hGen (List.range n) (fun i hi => by
    have hi' := List.mem_range.mp hi
    have hNW : addr.toNat + i < 2 ^ 32 := by have := sram_top_lt_pow32; have := hSpan.2; omega
    have hAt := bv32_add_ofNat_toNat hNW
    exact hSram _ (by have := hSpan.1; omega) (by have := hSpan.2; omega))
  exact ⟨Int.ofBytes bs, by rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, hbs]; rfl⟩

theorem storeBytes_get?_eq_or {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 32) (k : BitVec 32) :
    (Mem.storeBytes m a bs).get? k =
      if (k - a).toNat < bs.length then bs[(k - a).toNat]? else m.get? k := by
  rw [LeanQbe.T.mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union, get?_At bs a k hlen, Std.ExtHashMap.get?_eq_getElem?]
  by_cases hlt : (k - a).toNat < bs.length
  · rw [ite_eq_left hlt, List.getElem?_eq_getElem hlt]; rfl
  · rw [ite_eq_right hlt, List.getElem?_eq_none (by omega)]; rfl
theorem storeBytes_get?_outside {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 32) {k : BitVec 32}
    (hOut : ∀ i < bs.length, k ≠ a + BitVec.ofNat 32 i) :
    (Mem.storeBytes m a bs).get? k = m.get? k := by
  rw [storeBytes_get?_eq_or hlen k]; split
  · rename_i hlt; exfalso
    have hself : BitVec.ofNat 32 (k - a).toNat = k - a :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - a).isLt)
    exact hOut (k - a).toNat hlt (by rw [hself, BitVec.add_comm, BitVec.sub_add_cancel])
  · rfl
theorem storeBytes_get?_inside {m : Mem 32} {a : BitVec 32} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 32) {i : Nat} (hi : i < bs.length) :
    (Mem.storeBytes m a bs).get? (a + BitVec.ofNat 32 i) = some bs[i] := by
  rw [storeBytes_get?_eq_or hlen (a + BitVec.ofNat 32 i)]
  have hsub : (a + BitVec.ofNat 32 i - a).toNat = i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  rw [hsub, ite_eq_left hi, List.getElem?_eq_getElem hi]
theorem sram_storeInt_preserves_sramMapped {dmem : Mem 32} (hSram : SramMapped dmem)
    (addr : BitVec 32) (n : Nat) (hn : n ≤ 2 ^ 32) (v : Int) :
    SramMapped (Mem.storeInt dmem addr n v) := by
  intro k hLo hHi; rw [LeanQbe.T.mem_storeInt_def]
  rw [storeBytes_get?_eq_or (by rw [Int.toBytes_length]; exact hn) k]; split
  · rename_i hlt; exact ⟨(Int.toBytes n v)[(k - addr).toNat], List.getElem?_eq_getElem hlt⟩
  · exact hSram k hLo hHi
theorem loadInt_storeInt_disjoint_by_pred {dmem : Mem 32}
    {a1 a2 : BitVec 32} {n1 n2 : Nat} {v : Int} (hn2 : n2 ≤ 2 ^ 32)
    (hDisj : ∀ i < n1, ∀ j < n2, a1 + BitVec.ofNat 32 i ≠ a2 + BitVec.ofNat 32 j) :
    Mem.loadInt (Mem.storeInt dmem a2 n2 v) a1 n1 = Mem.loadInt dmem a1 n1 := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_storeInt_def]
  congr 1; rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 1; apply List.map_congr_left; intro i hi
  apply storeBytes_get?_outside (by rw [Int.toBytes_length]; exact hn2)
  intro j hj; rw [Int.toBytes_length] at hj; exact hDisj i (List.mem_range.mp hi) j hj
theorem sram_storeInt_preserves_layout {dmem : Mem 32} (hLayout : Bao1xMmioMemLayout dmem)
    {addr : BitVec 32} {n : Nat} (hSpan : InSramSpan addr n) (v : Int) :
    Bao1xMmioMemLayout (Mem.storeInt dmem addr n v) := by
  have hn : n ≤ 2 ^ 32 := by have := sram_top_lt_pow32; have := hSpan.2; omega
  have hDisjAt : ∀ (k : BitVec 32), (k.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ k.toNat) →
      ∀ j < n, k ≠ addr + BitVec.ofNat 32 j := by
    intro k hk j hj heq; have hTo := congrArg BitVec.toNat heq
    rw [bv32_add_ofNat_toNat (by have := sram_top_lt_pow32; have := hSpan.2; omega)] at hTo
    have := hSpan.1; have := hSpan.2; omega
  have hM0M1 : ∀ a : BitVec 32, (boot0Aperture a = .m0 ∨ boot0Aperture a = .m1) →
      ∀ wBytes, wBytes > 0 → Mem.loadInt (Mem.storeInt dmem addr n v) a wBytes = none := by
    intro a hAp wBytes hw; have h1 := hLayout.1 a hAp 1 (by decide)
    have hGetNone : dmem.get? a = none := by
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h1
      simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
        id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h1
      cases hg : dmem.get? a with | none => rfl | some _ => rw [hg] at h1; simp at h1
    have hNotSram : a.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ a.toNat := by
      by_cases hLo : SRAM_BASE.toNat ≤ a.toNat
      · by_cases hHi : a.toNat < SRAM_TOP.toNat
        · exact False.elim (sram_disjoint_m0_m1 hLo hHi hAp)
        · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hGetNone' : (Mem.storeInt dmem addr n v).get? a = none := by
      rw [LeanQbe.T.mem_storeInt_def, storeBytes_get?_outside (by rw [Int.toBytes_length]; exact hn)
        (fun j hj => by rw [Int.toBytes_length] at hj; exact hDisjAt a hNotSram j hj)]
      exact hGetNone
    cases wBytes with
    | zero => omega
    | succ _ =>
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
      simp only [List.map_cons, BitVec.add_zero, hGetNone', List.mapM_cons, id_eq,
        Option.bind_eq_bind]; rfl
  have hRomDisj : ∀ (off w : Nat), off + w ≤ bao1xBoot0Size →
      Mem.loadInt (Mem.storeInt dmem addr n v) (BOOT0_START + BitVec.ofNat 32 off) w =
        Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) w := by
    intro off w hw; apply loadInt_storeInt_disjoint_by_pred hn; intro i hi j hj
    have hRomEnd : BOOT0_START.toNat + bao1xBoot0Size = 0x6001_6c70 := by decide
    have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
    have hSum : (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i).toNat =
        BOOT0_START.toNat + off + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)]; omega
    exact hDisjAt _ (Or.inl (by omega)) j hj
  exact ⟨hM0M1,
    fun off hoff => by rw [hRomDisj off 1 (by omega)]; exact hLayout.2.1 off hoff,
    fun off hoff => by rw [hRomDisj off 2 hoff]; exact hLayout.2.2.1 off hoff,
    fun off hoff => by rw [hRomDisj off 4 hoff]; exact hLayout.2.2.2 off hoff⟩
theorem mem_loadInt_storeInt_self {m : Mem 32} {a : BitVec 32} {n : Nat}
    (hn : n ≤ 2 ^ 32) (v : Int) :
    Mem.loadInt (Mem.storeInt m a n v) a n = some (Int.ofBytes (Int.toBytes n v)) := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_loadBytes_def]
  have hlen : (Int.toBytes n v).length = n := Int.toBytes_length n v
  have hAux : ∀ (k : Nat), k ≤ (Int.toBytes n v).length →
      ((List.range k).map (fun i =>
        (Mem.storeBytes m a (Int.toBytes n v)).get? (a + BitVec.ofNat 32 i))).mapM id =
        some ((Int.toBytes n v).take k) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.mapM_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [storeBytes_get?_inside (by omega) (by omega)]
      simp only [Option.bind_some, Option.some.injEq]
      exact (List.take_succ_eq_append_getElem (by omega)).symm
  have h := hAux (Int.toBytes n v).length (Nat.le_refl _)
  rw [hlen] at h; rw [List.take_of_length_le (by omega)] at h; rw [h]; rfl

/-! ## 5. Declarative MMIO-Log Subsequence & Segment Composition -/

def checkSubseq {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then checkSubseq xs ys else checkSubseq (x :: xs) ys
theorem sublist_of_checkSubseq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs ys : List α}, checkSubseq xs ys = true → List.Sublist xs ys
  | [], [], _ => .slnil
  | [], _ :: ys, _ => .cons _ (sublist_of_checkSubseq (by cases ys <;> rfl))
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold checkSubseq at h; split at h
    · rename_i heq; have hxy : x = y := beq_iff_eq.mp heq
      subst hxy; exact .cons_cons _ (sublist_of_checkSubseq h)
    · exact .cons _ (sublist_of_checkSubseq h)
theorem hasOrderedMmio_append_sfx {a b xs : List (MmioEvent 32)}
    (hx : HasOrderedMmio a xs) : HasOrderedMmio (a ++ b) xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons _ rs _ =>
    cases rs with
    | nil => exact List.mem_append_left b hx
    | cons _ _ => rcases hx with ⟨p', s', rfl, hr⟩; exact ⟨p', s' ++ b, by simp, hr⟩
theorem HasOrderedMmio.of_segments (log0 : List (MmioEvent 32)) :
    ∀ (segs : List (List (MmioEvent 32) × List (MmioEvent 32))),
      (∀ seg ∈ segs, HasOrderedMmio seg.1 seg.2) →
      HasOrderedMmio ((segs.map Prod.fst).reverse.flatten ++ log0) (segs.map Prod.snd).flatten
  | [], _ => trivial
  | (pfx1, spec1) :: rest, hAll => by
    have h1 := hAll (pfx1, spec1) (List.mem_cons_self ..)
    have hRest := HasOrderedMmio.of_segments [] rest
      (fun s hs => hAll s (List.mem_cons_of_mem _ hs))
    simp only [List.append_nil] at hRest
    simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
    exact hasOrderedMmio_concat (hasOrderedMmio_append_sfx h1) hRest

/-! ## 6. One-Shot `symExecSteps_run` Runners & Step Combinators -/

theorem symExecSteps_succ {n : Nat} {s s1 s2 : SymBlockState}
    (h1 : symExecStep s = some s1) (h2 : symExecSteps n s1 = some s2) :
    symExecSteps (n + 1) s = some s2 := by dsimp only [symExecSteps]; rw [h1]; exact h2
theorem symExecStep_of_alu {pc : BitVec 32} {regs : SymRegs} {sz : Nat} {op : Operation}
    {s' : SymBlockState} (hd : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hAlu : symExecAlu sz op { pc := pc, regs := regs } = some s') :
    symExecStep { pc := pc, regs := regs } = some s' := by
  unfold symExecStep; rw [hd]; dsimp only; unfold symExecOp; rw [hAlu]
theorem symExecSteps_run {α : Type} (env : MmioEnv 32)
    (n : Nat) (sym : SymBlockState) (obs : SymBlockState → α) (expected : α)
    {st : MmioState 32} (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st) (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hCheck : (symExecSteps n sym).map obs = some expected) :
    ∃ sym' st', symExecSteps n sym = some sym' ∧ obs sym' = expected ∧
      Boot0Steps env n st st' ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      sym'.matches st' ∧ MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted := by
  cases hEq : symExecSteps n sym with
  | none => rw [hEq] at hCheck; cases hCheck
  | some sym' =>
    rw [hEq] at hCheck
    obtain ⟨_, st', hSteps, hL', hM', hExt', hOrd'⟩ :=
      symExecSteps_sound env n hLayout hTr hMatch hOrd hEq
    exact ⟨sym', st', rfl, Option.some.inj hCheck, hSteps, hL', hM', hExt', hOrd'⟩
theorem symExecSteps_run_empty {α : Type} (env : MmioEnv 32)
    (n : Nat) (startPc : BitVec 32) (obs : SymBlockState → α) (expected : α)
    {st : MmioState 32} (hPc : st.mach.pc = pc64 startPc)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hCheck : (symExecSteps n { pc := startPc, regs := SymRegs.empty }).map obs = some expected) :
    ∃ sym' st', obs sym' = expected ∧ Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧ sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧ HasOrderedMmio st'.mmioLog sym'.emitted := by
  obtain ⟨sym', st', _, hObs, hSteps, hL', hM', hExt', hOrd'⟩ :=
    symExecSteps_run env n { pc := startPc, regs := SymRegs.empty } obs expected hLayout
      (fun _ h => by cases h) ⟨hPc, SymRegs.empty_agrees _, fun _ h => by cases h⟩ trivial hCheck
  exact ⟨sym', st', hObs, hSteps, hL', hM', hExt', hOrd'⟩
theorem symExecSteps_run_pfx {α : Type} (env : MmioEnv 32)
    (n : Nat) (sym : SymBlockState) (obs : SymBlockState → α) (expected : α)
    {st : MmioState 32} (hEm0 : sym.emitted = [])
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st) (hCheck : (symExecSteps n sym).map obs = some expected) :
    ∃ sym' st' pfx, symExecSteps n sym = some sym' ∧ obs sym' = expected ∧
      Boot0Steps env n st st' ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      sym'.matches st' ∧ st'.mmioLog = pfx ++ st.mmioLog ∧
      HasOrderedMmio pfx sym'.emitted := by
  cases hEq : symExecSteps n sym with
  | none => rw [hEq] at hCheck; cases hCheck
  | some sym' =>
    rw [hEq] at hCheck; let stEmpty : MmioState 32 := { st with mmioLog := [] }
    obtain ⟨_, stE', hStepsE, hLE', hME', _, hOrdE'⟩ :=
      symExecSteps_sound env n (st := stEmpty) hLayout hTr hMatch (by rw [hEm0]; trivial) hEq
    have hStepsApp := mmioByteSteps_append_log (cfg := bao1xCfg) st.mmioLog hStepsE
    have hStEq : ({ stEmpty with mmioLog := stEmpty.mmioLog ++ st.mmioLog } : MmioState 32) = st :=
      by cases st; rfl
    rw [hStEq] at hStepsApp
    exact ⟨sym', { stE' with mmioLog := stE'.mmioLog ++ st.mmioLog }, stE'.mmioLog,
      rfl, Option.some.inj hCheck, hStepsApp, hLE', hME', rfl, hOrdE'⟩

/-! ## 7. Generic Machine-Code Loop Combinators (Countdown, MMIO Poll, Strided Store) -/

def mkNextState (env : MmioEnv 32) (st : MmioState 32) (regs' : RegFile 32)
    (dmem' : Mem 32) (pc' : BitVec 32) (log' : List (MmioEvent 32)) : MmioState 32 :=
  { mach := ⟨{ regs := regs', dmem := dmem',
               csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, pc64 pc'⟩
  , mmioLog := log', tick := st.tick + 1 }
inductive BrKind where | beq | bne | bltu | bgeu deriving DecidableEq, Repr
def BrKind.toOp : BrKind → Reg → Reg → Int64 → Operation
  | .beq,  r1, r2, imm => .BEQ  r1 r2 (.int64 imm)
  | .bne,  r1, r2, imm => .BNE  r1 r2 (.int64 imm)
  | .bltu, r1, r2, imm => .BLTU r1 r2 (.int64 imm)
  | .bgeu, r1, r2, imm => .BGEU r1 r2 (.int64 imm)
def BrKind.eval : BrKind → BitVec 32 → BitVec 32 → Bool
  | .beq, v1, v2 => v1 == v2 | .bne, v1, v2 => v1 != v2
  | .bltu, v1, v2 => v1.ult v2 | .bgeu, v1, v2 => !v1.ult v2
theorem boot0Step_br {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} (k : BrKind) {r1 r2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨k.toOp r1 r2 imm⟩))
    (hAl : k.eval (st.mach.data.regs.get r1) (st.mach.data.regs.get r2) = true →
      (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    Boot0Step env st (mkNextState env st st.mach.data.regs st.mach.data.dmem
      (if k.eval (st.mach.data.regs.get r1) (st.mach.data.regs.get r2)
       then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz) st.mmioLog) := by
  apply boot0Step_of_eval hPc hDec; intro uCause
  cases k <;> (
    dsimp only [BrKind.eval] at hAl
    unfold BrKind.toOp BrKind.eval execDecoded Instr.interp Operation.interp
      ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, bao1xCfg]
    split
    · rename_i hT; rw [pc64_add_int64]; simp only [hAl hT, ↓reduceIte, evalEffectsMmio, pc64]
    · simp only [evalEffectsMmio, pc64_add_nat])
theorem boot0Step_addi {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd rs1 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADDI rd rs1 (.int64 imm)⟩)) :
    Boot0Step env st (mkNextState env st
      (st.mach.data.regs.set rd (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32))
      st.mach.data.dmem (pc + BitVec.ofNat 32 sz) st.mmioLog) := by
  apply boot0Step_of_eval hPc hDec; intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
  rw [pc64_add_nat]
theorem boot0Step_andi {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd rs1 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ANDI rd rs1 (.int64 imm)⟩)) :
    Boot0Step env st (mkNextState env st
      (st.mach.data.regs.set rd (st.mach.data.regs.get rs1 &&& imm.toBitVec.setWidth 32))
      st.mach.data.dmem (pc + BitVec.ofNat 32 sz) st.mmioLog) := by
  apply boot0Step_of_eval hPc hDec; intro uCause
  unfold execDecoded Instr.interp Operation.interp MachineData.setReg
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
  rw [pc64_add_nat]
theorem boot0Step_mmio_lw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd breg : Reg} {imm : Int64} {addr : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LW rd { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    let rv := env.mmioRead st.tick addr 32
    Boot0Step env st (mkNextState env st (st.mach.data.regs.set rd rv) st.mach.data.dmem
      (pc + BitVec.ofNat 32 sz) (.read addr rv 32 :: st.mmioLog)) := by
  apply boot0Step_of_eval hPc hDec; intro uCause; have hNone := hLayout.1 addr hAp 4 (by decide)
  unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl), hNone]
  dsimp only [evalEffectsMmio, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
  rw [pc64_add_nat, bv32_zeroExtend_self, BitVec.ofInt_ofBytes_toBytes 32 4 rfl,
    bv32_signExtend_self]
theorem boot0Step_sram_sw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {addr : BitVec 32} (hSram : SramMapped st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true) (hSpan : InSramSpan addr 4) :
    Boot0Step env st (mkNextState env st st.mach.data.regs
      (Mem.storeInt st.mach.data.dmem addr 4 (st.mach.data.regs.get rs2).toInt)
      (pc + BitVec.ofNat 32 sz) st.mmioLog) := by
  apply boot0Step_of_eval hPc hDec; intro uCause
  obtain ⟨_, hLoad⟩ := sram_loadInt_isSome hSram hSpan
  unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hLoad]
  dsimp only [evalEffectsMmio]; rw [pc64_add_nat, bv32_setWidth_self]

theorem step_next {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {ins : Instr}
    (regs' : RegFile 32) (dmem' : Mem 32) (pc' : BitVec 32) (log' : List (MmioEvent 32))
    (hPc : st.mach.pc = pc64 pc) (hDec : boot0FetchDecode pc = some (sz, ins))
    (hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause =
      some (⟨{ regs := regs', dmem := dmem',
               csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
             pc64 pc'⟩, log')) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 pc' ∧ st'.mach.data.regs = regs' ∧
      st'.mach.data.dmem = dmem' ∧ st'.mmioLog = log' :=
  ⟨mkNextState env st regs' dmem' pc' log', boot0Step_of_eval hPc hDec hEv, rfl, rfl, rfl, rfl⟩

theorem step_lui {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.LUI rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [bv32_signExtend_self, pc64_add_nat])

theorem step_auipc {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.AUIPC rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + ((imm.toBitVec.setWidth 32) <<< 12)) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat, pc32_pc64, bv32_signExtend_self])

theorem step_addi {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat])

theorem step_xori {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.XORI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ^^^ imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat])

theorem step_ori {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ORI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ||| imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat])

theorem step_andi {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ANDI rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 &&& imm.toBitVec.setWidth 32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [h1, pc64_add_nat])

theorem step_slli {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {sh : Nat} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (hSh : sh < 32) (h1 : st.mach.data.regs.get rs1 = v1)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SLLI rd rs1 sh⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 <<< sh) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [h1, pc64_add_nat])

theorem step_add {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.ADD rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 + v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat])

theorem step_sub {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SUB rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 - v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat])

theorem step_xor {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.XOR rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ^^^ v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat])

theorem step_or {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.OR rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 ||| v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat])

theorem step_sltu {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SLTU rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (if v1.ult v2 then 1#32 else 0#32) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat])

theorem step_mul {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 rs2 : Reg} {v1 v2 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc)
    (h1 : st.mach.data.regs.get rs1 = v1) (h2 : st.mach.data.regs.get rs2 = v2)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.MUL rd rs1 rs2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (v1 * v2) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [h1, h2, pc64_add_nat])

theorem step_fence_i {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hDec : boot0FetchDecode pc = some (sz, ⟨.FENCE_I⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat])

theorem step_cflush {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hDec : boot0FetchDecode pc = some (sz, ⟨.CFLUSH_D_L1⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [pc64_add_nat])

theorem step_jal {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JAL rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mach.pc = pc64 (pc + imm.toBitVec.setWidth 32) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat, pc32_pc64, pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte]; rfl)

theorem step_jalr {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
    {sz : Nat} {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 pc) (h1 : st.mach.data.regs.get rs1 = v1)
    (hAl : ((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JALR rd rs1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧
      st'.mach.pc = pc64 ((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32) ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧ st'.mmioLog = st.mmioLog :=
  step_next _ _ _ _ hPc hDec (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    have hTgt : (Int64.ofBitVec
        (((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
        (v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32 := pc32_pc64 _
    have hLnk : (Int64.ofBitVec ((pc + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
        pc + BitVec.ofNat 32 sz := pc32_pc64 _
    simp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
      bao1xCfg, h1, pc32_pc64, hTgt, hLnk, hAl, ↓reduceIte]; rfl)

/-- **Loop Combinator 1 (`boot0_countdown_loop`):** `(bodySteps + 1)`-step countdown loop. -/
theorem boot0_countdown_loop {env : MmioEnv 32} (Inv : MmioState 32 → Prop) (cnt : Reg)
    (bodySteps : Nat) (pcHead pcBr pcExit : BitVec 32) (szBr : Nat) (imm : Int64)
    (hDecBr : boot0FetchDecode pcBr = some (szBr, ⟨.BNE cnt .x0 (.int64 imm)⟩))
    (hBack : pcBr + imm.toBitVec.setWidth 32 = pcHead)
    (hFall : pcBr + BitVec.ofNat 32 szBr = pcExit) (hAlH : pcHead.toNat % 2 = 0)
    (hInvBr : ∀ s s', Inv s → s'.mach.data.regs = s.mach.data.regs →
      s'.mach.data.dmem = s.mach.data.dmem → s'.mmioLog = s.mmioLog → Inv s')
    (hBody : ∀ (r : Nat) (s : MmioState 32), Inv s → s.mach.pc = pc64 pcHead →
      s.mach.data.regs.get cnt = BitVec.ofNat 32 (r + 1) →
      ∃ s1, Boot0Steps env bodySteps s s1 ∧ Inv s1 ∧
        s1.mach.pc = pc64 pcBr ∧ s1.mach.data.regs.get cnt = BitVec.ofNat 32 r) :
    ∀ (d : Nat) (st : MmioState 32), 0 < d → d < 2 ^ 32 → Inv st → st.mach.pc = pc64 pcHead →
      st.mach.data.regs.get cnt = BitVec.ofNat 32 d →
      ∃ st', Boot0Steps env ((bodySteps + 1) * d) st st' ∧
        Inv st' ∧ st'.mach.pc = pc64 pcExit ∧ st'.mach.data.regs.get cnt = 0#32 := by
  intro d; induction d with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro st _ hlt hInv hPc hCnt
    obtain ⟨s1, hB, hInv1, hPc1, hCnt1⟩ := hBody r st hInv hPc hCnt
    have hStepBr := boot0Step_br (env := env) (st := s1) .bne hPc1 hDecBr
      (fun _ => by rw [hBack]; exact hAlH)
    cases r with
    | zero =>
      have hC : BrKind.bne.eval (s1.mach.data.regs.get cnt) (s1.mach.data.regs.get .x0) = false :=
        by rw [regFile_get_x0, hCnt1]; decide
      simp only [hC, Bool.false_eq_true, ↓reduceIte, hFall] at hStepBr
      let s2 := mkNextState env s1 s1.mach.data.regs s1.mach.data.dmem pcExit s1.mmioLog
      refine ⟨s2, ?_, hInvBr s1 s2 hInv1 rfl rfl rfl, rfl, hCnt1⟩
      simpa [Nat.mul_one] using boot0Steps_trans hB (.step hStepBr (.refl (cfg := bao1xCfg) s2))
    | succ r' =>
      have hC : BrKind.bne.eval (s1.mach.data.regs.get cnt) (s1.mach.data.regs.get .x0) = true := by
        rw [regFile_get_x0, hCnt1]; unfold BrKind.eval; apply bne_iff_ne.mpr; intro heq
        have hn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at hn; change (r' + 1) % 2 ^ 32 = 0 at hn; omega
      simp only [hC, ↓reduceIte, hBack] at hStepBr
      let s2 := mkNextState env s1 s1.mach.data.regs s1.mach.data.dmem pcHead s1.mmioLog
      obtain ⟨st', hRest, hInvE, hPcE, hCntE⟩ :=
        ih s2 (Nat.succ_pos r') (by omega) (hInvBr s1 s2 hInv1 rfl rfl rfl) rfl hCnt1
      have hArith : bodySteps + ((bodySteps + 1) * (r' + 1) + 1) = (bodySteps + 1) * (r' + 2) := by
        rw [Nat.mul_succ (bodySteps + 1) (r' + 1)]; omega
      exact ⟨st', by simpa [hArith] using boot0Steps_trans hB (.step hStepBr hRest),
        hInvE, hPcE, hCntE⟩
private theorem boot0_poll_ind {env : MmioEnv 32} (stepLen : Nat) (base tmp : Reg)
    (hTmpNeBase : tmp ≠ base) (baseVal pcHead pcExit addr : BitVec 32) (P : BitVec 32 → Prop)
    (hIter : ∀ (s : MmioState 32) (b : Bool),
      Bao1xMmioMemLayout s.mach.data.dmem → s.mach.pc = pc64 pcHead →
      s.mach.data.regs.get base = baseVal →
      (b = true → P (env.mmioRead s.tick addr 32)) →
      (b = false → ¬ P (env.mmioRead s.tick addr 32)) →
      ∃ s', Boot0Steps env stepLen s s' ∧ s'.mach.pc = pc64 (if b then pcHead else pcExit) ∧
        s'.mach.data.dmem = s.mach.data.dmem ∧ s'.tick = s.tick + stepLen ∧
        (∀ r, r ≠ tmp → s'.mach.data.regs.get r = s.mach.data.regs.get r) ∧
        MmioLogExtends s.mmioLog s'.mmioLog ∧
        HasMmioEvent s'.mmioLog (.read addr (env.mmioRead s.tick addr 32) 32)) :
    ∀ (k : Nat) (st : MmioState 32), Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.pc = pc64 pcHead → st.mach.data.regs.get base = baseVal →
      (∀ i < k, P (env.mmioRead (st.tick + stepLen * i) addr 32)) →
      ¬ P (env.mmioRead (st.tick + stepLen * k) addr 32) →
      ∃ st', Boot0Steps env (stepLen * (k + 1)) st st' ∧
        st'.mach.pc = pc64 pcExit ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
        (∀ r, r ≠ tmp → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasMmioEvent st'.mmioLog
          (.read addr (env.mmioRead (st.tick + stepLen * k) addr 32) 32) := by
  intro k; induction k with
  | zero =>
    intro st hL hP hB _ hExit
    obtain ⟨s', hS, hP', hD', _, hR', hE', hEv'⟩ :=
      hIter st false hL hP hB (fun h => by cases h) (fun _ => by simpa using hExit)
    exact ⟨s', by simpa [Nat.mul_one] using hS, hP', hD', hR', hE', by simpa using hEv'⟩
  | succ k' ih =>
    intro st hL hP hB hBusy hExit
    obtain ⟨s1, hS1, hP1, hD1, hT1, hR1, hE1, _⟩ :=
      hIter st true hL hP hB (fun _ => by simpa using hBusy 0 (Nat.zero_lt_succ k'))
        (fun h => by cases h)
    have hTick : ∀ i, s1.tick + stepLen * i = st.tick + stepLen * (i + 1) := fun i => by
      rw [hT1, Nat.mul_succ]; omega
    obtain ⟨st', hRest, hPE, hDE, hRE, hEE, hEvE⟩ :=
      ih s1 (hD1 ▸ hL) hP1 (by rw [hR1 base hTmpNeBase.symm, hB])
        (fun i hi => by simpa [hTick i] using hBusy (i + 1) (Nat.succ_lt_succ hi))
        (by simpa [hTick k'] using hExit)
    have hArith : stepLen + stepLen * (k' + 1) = stepLen * (k' + 2) := by
      rw [Nat.mul_succ stepLen (k' + 1)]; omega
    exact ⟨st', by simpa [hArith] using boot0Steps_trans hS1 hRest, hPE, hDE.trans hD1,
      fun r hr => (hRE r hr).trans (hR1 r hr), hE1.trans hEE, by simpa [hTick k'] using hEvE⟩
/-- **Loop Combinator 2a (`boot0_mmio_poll_loop`):** 2-insn MMIO busy-wait loop. -/
theorem boot0_mmio_poll_loop {env : MmioEnv 32} (waitZero : Bool) (base tmp : Reg)
    (hTmpNe0 : tmp ≠ .x0) (hTmpNeBase : tmp ≠ base) (pcHead pcBr pcExit : BitVec 32)
    (sz0 sz1 : Nat) (off imm : Int64) (addr : BitVec 32)
    (hDec0 : boot0FetchDecode pcHead = some (sz0, ⟨.LW tmp { base := base, offset := .int64 off }⟩))
    (hDec1 : boot0FetchDecode pcBr =
      some (sz1, ⟨(if waitZero then BrKind.bne else BrKind.beq).toOp tmp .x0 imm⟩))
    (hMid : pcHead + BitVec.ofNat 32 sz0 = pcBr)
    (hBack : pcBr + imm.toBitVec.setWidth 32 = pcHead)
    (hFall : pcBr + BitVec.ofNat 32 sz1 = pcExit) (hAlH : pcHead.toNat % 2 = 0)
    (hAlA : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    ∀ (k : Nat) (st : MmioState 32), Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.pc = pc64 pcHead → st.mach.data.regs.get base + off.toBitVec.setWidth 32 = addr →
      (∀ i < k, (if waitZero then env.mmioRead (st.tick + 2 * i) addr 32 != 0#32
                 else env.mmioRead (st.tick + 2 * i) addr 32 == 0#32) = true) →
      (if waitZero then env.mmioRead (st.tick + 2 * k) addr 32 != 0#32
       else env.mmioRead (st.tick + 2 * k) addr 32 == 0#32) = false →
      ∃ st', Boot0Steps env (2 * (k + 1)) st st' ∧
        st'.mach.pc = pc64 pcExit ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
        (∀ r, r ≠ tmp → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasMmioEvent st'.mmioLog (.read addr (env.mmioRead (st.tick + 2 * k) addr 32) 32) := by
  intro k st hL0 hP0 hAddr0 hBusy hExit
  let P : BitVec 32 → Prop := fun v => (if waitZero then v != 0#32 else v == 0#32) = true
  refine boot0_poll_ind (env := env) 2 base tmp hTmpNeBase (st.mach.data.regs.get base)
    pcHead pcExit addr P (fun s b hL hP hB hT hF => by
      let rv := env.mmioRead s.tick addr 32
      let s1 := mkNextState env s (s.mach.data.regs.set tmp rv) s.mach.data.dmem
        (pcHead + BitVec.ofNat 32 sz0) (.read addr rv 32 :: s.mmioLog)
      have hS0 : Boot0Step env s s1 :=
        boot0Step_mmio_lw hL hP hDec0 (by rw [hB]; exact hAddr0) hAlA hAp
      have hS1 := boot0Step_br (env := env) (st := s1)
        (if waitZero then .bne else .beq) (congrArg pc64 hMid) hDec1
        (fun _ => by rw [hBack]; exact hAlH)
      have hCond : (if waitZero then BrKind.bne else BrKind.beq).eval
          (s1.mach.data.regs.get tmp) (s1.mach.data.regs.get .x0) = b := by
        dsimp only [s1, mkNextState]; rw [regFile_get_set_same _ hTmpNe0, regFile_get_x0]
        cases b
        · have hNe : (if waitZero then rv != 0#32 else rv == 0#32) = false :=
            Bool.eq_false_iff.mpr (hF rfl)
          cases waitZero <;> simpa [BrKind.eval] using hNe
        · have hTr : (if waitZero then rv != 0#32 else rv == 0#32) = true := hT rfl
          cases waitZero <;> simpa [BrKind.eval] using hTr
      simp only [hCond, hBack, hFall] at hS1
      exact ⟨_, .step hS0 (.step hS1 (.refl (cfg := bao1xCfg) _)), rfl, rfl, rfl,
        fun r hr => regFile_get_set_of_ne _ hr.symm _, ⟨[_], rfl⟩, List.mem_cons_self ..⟩)
    k st hL0 hP0 rfl hBusy (by unfold P; rw [hExit]; decide)
/-- **Loop Combinator 2b (`boot0_mmio_masked_poll_loop`):** 3-insn masked MMIO poll loop. -/
theorem boot0_mmio_masked_poll_loop {env : MmioEnv 32} (base tmp : Reg)
    (hTmpNe0 : tmp ≠ .x0) (hTmpNeBase : tmp ≠ base) (pcHead pcAnd pcBr pcExit : BitVec 32)
    (sz0 sz1 sz2 : Nat) (off mask imm : Int64) (addr : BitVec 32)
    (hDec0 : boot0FetchDecode pcHead = some (sz0, ⟨.LW tmp { base := base, offset := .int64 off }⟩))
    (hDec1 : boot0FetchDecode pcAnd = some (sz1, ⟨.ANDI tmp tmp (.int64 mask)⟩))
    (hDec2 : boot0FetchDecode pcBr = some (sz2, ⟨.BEQ tmp .x0 (.int64 imm)⟩))
    (hM0 : pcHead + BitVec.ofNat 32 sz0 = pcAnd) (hM1 : pcAnd + BitVec.ofNat 32 sz1 = pcBr)
    (hBack : pcBr + imm.toBitVec.setWidth 32 = pcHead)
    (hFall : pcBr + BitVec.ofNat 32 sz2 = pcExit) (hAlH : pcHead.toNat % 2 = 0)
    (hAlA : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    ∀ (k : Nat) (st : MmioState 32), Bao1xMmioMemLayout st.mach.data.dmem →
      st.mach.pc = pc64 pcHead → st.mach.data.regs.get base + off.toBitVec.setWidth 32 = addr →
      (∀ i < k, (env.mmioRead (st.tick + 3 * i) addr 32 &&& mask.toBitVec.setWidth 32) = 0#32) →
      (env.mmioRead (st.tick + 3 * k) addr 32 &&& mask.toBitVec.setWidth 32) ≠ 0#32 →
      ∃ st', Boot0Steps env (3 * (k + 1)) st st' ∧
        st'.mach.pc = pc64 pcExit ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
        (∀ r, r ≠ tmp → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasMmioEvent st'.mmioLog (.read addr (env.mmioRead (st.tick + 3 * k) addr 32) 32) := by
  intro k st hL0 hP0 hAddr0 hBusy hExit
  refine boot0_poll_ind (env := env) 3 base tmp hTmpNeBase (st.mach.data.regs.get base)
    pcHead pcExit addr (fun v => (v &&& mask.toBitVec.setWidth 32) = 0#32)
    (fun s b hL hP hB hT hF => by
      let rv := env.mmioRead s.tick addr 32
      let s1 := mkNextState env s (s.mach.data.regs.set tmp rv) s.mach.data.dmem
        (pcHead + BitVec.ofNat 32 sz0) (.read addr rv 32 :: s.mmioLog)
      let s2 := mkNextState env s1
        (s1.mach.data.regs.set tmp (s1.mach.data.regs.get tmp &&& mask.toBitVec.setWidth 32))
        s1.mach.data.dmem (pcAnd + BitVec.ofNat 32 sz1) s1.mmioLog
      have hS0 : Boot0Step env s s1 :=
        boot0Step_mmio_lw hL hP hDec0 (by rw [hB]; exact hAddr0) hAlA hAp
      have hS1 : Boot0Step env s1 s2 := boot0Step_andi (congrArg pc64 hM0) hDec1
      have hS2 := boot0Step_br (env := env) (st := s2) .beq (congrArg pc64 hM1) hDec2
        (fun _ => by rw [hBack]; exact hAlH)
      have hCond : BrKind.beq.eval (s2.mach.data.regs.get tmp) (s2.mach.data.regs.get .x0) = b := by
        dsimp only [s2, s1, mkNextState, BrKind.eval]
        rw [regFile_get_set_same _ hTmpNe0, regFile_get_set_same _ hTmpNe0, regFile_get_x0]
        cases b <;> first | exact beq_false_of_ne (hF rfl) | (rw [hT rfl]; rfl)
      simp only [hCond, hBack, hFall] at hS2
      exact ⟨_, .step hS0 (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) _))), rfl, rfl, rfl,
        fun r hr => by
          dsimp only [s2, s1, mkNextState]
          rw [regFile_get_set_of_ne _ hr.symm, regFile_get_set_of_ne _ hr.symm],
        ⟨[_], rfl⟩, List.mem_cons_self ..⟩)
    k st hL0 hP0 rfl hBusy hExit
/-- **Loop Combinator 3 (`boot0_mem_stride_loop`):** Generic strided store loop. -/
theorem boot0_mem_stride_loop {env : MmioEnv 32} (Inv : MmioState 32 → Prop)
    (brKind : BrKind) (hBrKind : brKind = .bltu ∨ brKind = .bne) (ptr endReg : Reg)
    (stride bodySteps : Nat) (pcHead pcBr pcExit : BitVec 32) (szBr : Nat) (imm : Int64)
    (hDecBr : boot0FetchDecode pcBr = some (szBr, ⟨brKind.toOp ptr endReg imm⟩))
    (hBack : pcBr + imm.toBitVec.setWidth 32 = pcHead)
    (hFall : pcBr + BitVec.ofNat 32 szBr = pcExit)
    (hAlH : pcHead.toNat % 2 = 0) (hStrPos : 0 < stride)
    (hInvBr : ∀ s s', Inv s → s'.mach.data.regs = s.mach.data.regs →
      s'.mach.data.dmem = s.mach.data.dmem → s'.mmioLog = s.mmioLog → Inv s')
    (hBody : ∀ (cur endAddr : BitVec 32) (s : MmioState 32), Inv s → s.mach.pc = pc64 pcHead →
      s.mach.data.regs.get ptr = cur → s.mach.data.regs.get endReg = endAddr →
      cur.toNat + stride ≤ endAddr.toNat →
      ∃ s1, Boot0Steps env bodySteps s s1 ∧ Inv s1 ∧ s1.mach.pc = pc64 pcBr ∧
        s1.mach.data.regs.get ptr = cur + BitVec.ofNat 32 stride ∧
        s1.mach.data.regs.get endReg = endAddr) :
    ∀ (k : Nat) (cur endAddr : BitVec 32) (st : MmioState 32), 0 < k →
      cur.toNat + stride * k = endAddr.toNat → Inv st → st.mach.pc = pc64 pcHead →
      st.mach.data.regs.get ptr = cur → st.mach.data.regs.get endReg = endAddr →
      ∃ st', Boot0Steps env ((bodySteps + 1) * k) st st' ∧
        Inv st' ∧ st'.mach.pc = pc64 pcExit ∧
        st'.mach.data.regs.get ptr = endAddr ∧ st'.mach.data.regs.get endReg = endAddr := by
  intro k; induction k with
  | zero => intro _ _ _ h0; omega
  | succ k' ih =>
    intro cur endAddr st _ hSpan hInv hPc hPtr hEnd
    have hEndLt := endAddr.isLt
    have hNW : cur.toNat + stride < 2 ^ 32 := by rw [Nat.mul_succ] at hSpan; omega
    obtain ⟨s1, hB, hInv1, hPc1, hPtr1, hEnd1⟩ :=
      hBody cur endAddr st hInv hPc hPtr hEnd (by rw [Nat.mul_succ] at hSpan; omega)
    have hStepBr := boot0Step_br (env := env) (st := s1) brKind hPc1 hDecBr
      (fun _ => by rw [hBack]; exact hAlH)
    have hNextNat := bv32_add_ofNat_toNat hNW
    cases k' with
    | zero =>
      have hEqEnd : cur + BitVec.ofNat 32 stride = endAddr :=
        BitVec.eq_of_toNat_eq (by rw [hNextNat]; omega)
      have hCond : brKind.eval (s1.mach.data.regs.get ptr) (s1.mach.data.regs.get endReg) =
          false := by
        rw [hPtr1, hEnd1, hEqEnd]
        rcases hBrKind with rfl | rfl <;> simp [BrKind.eval, BitVec.ult]
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, hFall] at hStepBr
      let s2 := mkNextState env s1 s1.mach.data.regs s1.mach.data.dmem pcExit s1.mmioLog
      refine ⟨s2, ?_, hInvBr s1 s2 hInv1 rfl rfl rfl, rfl,
        by dsimp only [s2, mkNextState]; rw [hPtr1, hEqEnd], hEnd1⟩
      simpa [Nat.mul_one] using boot0Steps_trans hB (.step hStepBr (.refl (cfg := bao1xCfg) s2))
    | succ m =>
      have hLtEnd : (cur + BitVec.ofNat 32 stride).toNat < endAddr.toNat := by
        rw [hNextNat]; rw [Nat.mul_succ, Nat.mul_succ] at hSpan; omega
      have hCond : brKind.eval (s1.mach.data.regs.get ptr) (s1.mach.data.regs.get endReg) =
          true := by
        rw [hPtr1, hEnd1]
        rcases hBrKind with rfl | rfl
        · unfold BrKind.eval BitVec.ult; exact decide_eq_true hLtEnd
        · unfold BrKind.eval; apply bne_iff_ne.mpr
          intro heq; have := congrArg BitVec.toNat heq; omega
      simp only [hCond, ↓reduceIte, hBack] at hStepBr
      let s2 := mkNextState env s1 s1.mach.data.regs s1.mach.data.dmem pcHead s1.mmioLog
      obtain ⟨st', hRest, hInvE, hPcE, hPtrE, hEndE⟩ :=
        ih (cur + BitVec.ofNat 32 stride) endAddr s2 (Nat.succ_pos m)
          (by rw [hNextNat]; rw [Nat.mul_succ] at hSpan; omega)
          (hInvBr s1 s2 hInv1 rfl rfl rfl) rfl hPtr1 hEnd1
      have hArith : bodySteps + ((bodySteps + 1) * (m + 1) + 1) = (bodySteps + 1) * (m + 2) := by
        rw [Nat.mul_succ (bodySteps + 1) (m + 1)]; omega
      exact ⟨st', by simpa [hArith] using boot0Steps_trans hB (.step hStepBr hRest),
        hInvE, hPcE, hPtrE, hEndE⟩

/-! ## 8. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.MmioByteSteps.deterministic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MmioByteSteps.deterministic
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sram_storeInt_preserves_layout'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sram_storeInt_preserves_layout
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.mem_loadInt_storeInt_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_loadInt_storeInt_self
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.sublist_of_checkSubseq'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms sublist_of_checkSubseq
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.HasOrderedMmio.of_segments'
depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms HasOrderedMmio.of_segments
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.symExecSteps_run_pfx'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms symExecSteps_run_pfx
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0_countdown_loop'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0_countdown_loop
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0_mmio_poll_loop'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0_mmio_poll_loop
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0_mmio_masked_poll_loop'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0_mmio_masked_poll_loop
/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0_mem_stride_loop'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0_mem_stride_loop

end
end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
