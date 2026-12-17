/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0AvEngine
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Certified Pure-Crypto Avoidance Summaries for `DECOMP` & All Leaf Field Ops
(`FiveCoreBoot0CryptoLeaf`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) `AvSummarySound` proofs over
`isCryptoPcB` for:
- `black_box` (`0x6000_df28`), aligned `memcpy` (`0x6001_3df4`), aligned `memset` (`0x6001_3dfc`),
- `fe_square` (`0x6001_05d2`), `fe_mul` (`0x6000_f630`), `fe_sub` (`0x6000_f556`),
- `fe_neg` (`0x6001_0fd0`), `fe_cond_assign` (`0x6001_1078`), `fe_to_bytes` (`0x6000_f124`),
- `fe_ct_eq` (`0x6000_f0ac`), `fe_pow2k` (`0x6001_0578`), `fe_pow22501` (`0x6001_03ee`),
- **`DECOMP` (`0x6001_1232`)** (`av_decomp_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (bv32_add_toNat_no_wrap)

/-! ## 1. Public Summary Descriptors (`@[expose] public`) -/

@[expose] public section

def avBlackBoxSummary : AvSummary := { entryPc := 0x6000_df28#32, stkNeed := 16 }
def avMemcpyAlSummary : AvSummary :=
  { entryPc := 0x6001_3df4#32, stkNeed := 16, isMemcpyAl := true }
def avMemsetAlSummary : AvSummary := { entryPc := 0x6001_3dfc#32, stkNeed := 0, isMemsetAl := true }
def avFeSquareSummary : AvSummary :=
  { entryPc := 0x6001_05d2#32, stkNeed := 272, a0Mode := 3, sz0 := 80, a1Mode := 1, sz1 := 40 }
def avFeMulSummary : AvSummary :=
  { entryPc := 0x6000_f630#32, stkNeed := 896, a0Mode := 3, sz0 := 40, a1Mode := 1, sz1 := 40,
    a2Mode := 1, sz2 := 40 }
def avFeSubSummary : AvSummary :=
  { entryPc := 0x6000_f556#32, stkNeed := 176, a0Mode := 3, sz0 := 40, a1Mode := 1, sz1 := 40 }
def avFeNegSummary : AvSummary :=
  { entryPc := 0x6001_0fd0#32, stkNeed := 160, a0Mode := 3, sz0 := 40, a1Mode := 1, sz1 := 40 }
def avFeCondAssignSummary : AvSummary :=
  { entryPc := 0x6001_1078#32, stkNeed := 48, a0Mode := 3, sz0 := 40, a1Mode := 1, sz1 := 40 }
def avFeToBytesSummary : AvSummary :=
  { entryPc := 0x6000_f124#32, stkNeed := 160, a0Mode := 3, sz0 := 32, a1Mode := 1, sz1 := 40 }
def avFeCtEqSummary : AvSummary :=
  { entryPc := 0x6000_f0ac#32, stkNeed := 256, a0Mode := 1, sz0 := 40, a1Mode := 1, sz1 := 40 }
def avFePow2kSummary : AvSummary :=
  { entryPc := 0x6001_0578#32, stkNeed := 416, a0Mode := 3, sz0 := 40, a1Mode := 1, sz1 := 40,
    a2Mode := 5 }
def avFePow22501Summary : AvSummary :=
  { entryPc := 0x6001_03ee#32, stkNeed := 1712, a0Mode := 3, sz0 := 80, a1Mode := 1, sz1 := 40 }
def avDecompSummary : AvSummary :=
  { entryPc := 0x6001_1232#32, stkNeed := 2448, a0Mode := 3, sz0 := 164, a1Mode := 2, sz1 := 32 }

def avBaseSumms : List AvSummary :=
  [avBlackBoxSummary, avMemcpyAlSummary, avMemsetAlSummary, avFeSquareSummary, avFeMulSummary,
   avFeSubSummary, avFeNegSummary, avFeCondAssignSummary, avFeToBytesSummary, avFeCtEqSummary,
   avFePow2kSummary, avFePow22501Summary]

end -- @[expose] public section

/-! ## 2. Private Helpers for Inductive Leaf Proofs (`memcpy`, `memset`, `pow2k`) -/

private theorem cl_sram_top_lt : SRAM_TOP.toNat < 2 ^ 32 := by decide

private theorem cl_rom_top_lt : 0x6000_0000 + bao1xBoot0Size < 2 ^ 32 := by decide

private theorem cl_ne_of_out {a b n j : Nat} (hOut : a < b ∨ b + n ≤ a) (hj : j < n)
    (hEq : a = b + j) : False := by
  rcases hOut with h | h
  · exact Nat.not_lt.mpr (Nat.le_add_right b j) (hEq ▸ h)
  · exact Nat.not_lt.mpr h (hEq ▸ Nat.add_lt_add_left hj b)

private theorem cl_out_of_sub {a lo hi lo' hi' : Nat} (h : a < lo ∨ hi ≤ a)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : a < lo' ∨ hi' ≤ a :=
  h.imp (fun hlt => Nat.lt_of_lt_of_le hlt h1) (Nat.le_trans h2)

private theorem cl_out_of_not_in {a b c : Nat} (h : ¬(b ≤ a ∧ a < c)) : a < b ∨ c ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => Or.inl hlt
  | Or.inr hge => Or.inr (Nat.le_of_not_lt fun hlt => h ⟨hge, hlt⟩)

private theorem cl_sub_step4 {n m : Nat} (hle : m + 1 ≤ n) :
    4 * (n - (m + 1)) + 4 = 4 * (n - m) := by
  rw [Nat.sub_add_eq, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.sub_pos_of_lt hle)]

private theorem cl_sub_le4 {n m : Nat} (hle : m + 1 ≤ n) : 4 * (n - (m + 1)) + 4 ≤ 4 * n := by
  rw [cl_sub_step4 hle]; exact Nat.mul_le_mul_left 4 (Nat.sub_le n m)

private theorem cl_sub_step1 {n m : Nat} (hle : m + 1 ≤ n) : n - (m + 1) + 1 = n - m := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hle)]

private theorem cl_mul4_sub_lt {a n m : Nat} (hle : m + 1 ≤ n) :
    a + 4 * (n - m) < a + 4 * n ↔ 0 < m := by
  constructor
  · intro hlt
    have hlt' := Nat.lt_of_add_lt_add_left hlt
    by_cases hm : m = 0
    · subst hm; rw [Nat.sub_zero] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)
    · exact Nat.pos_of_ne_zero hm
  · intro hpos
    apply Nat.add_lt_add_left
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.lt_of_lt_of_le hpos (Nat.le_of_succ_le hle))
      hpos) (by decide)

private theorem cl_sram_sub {b : BitVec 32} {tot off len : Nat} (hS : InSramSpan b tot)
    (hTo : (b + BitVec.ofNat 32 off).toNat = b.toNat + off) (hle : off + len ≤ tot) :
    InSramSpan (b + BitVec.ofNat 32 off) len :=
  ⟨hTo ▸ Nat.le_trans hS.1 (Nat.le_add_right _ _),
   hTo ▸ Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle _) hS.2⟩

private theorem cl_rom_sub {b : BitVec 32} {tot off len : Nat} (hR : InBoot0RomSpan b tot)
    (hTo : (b + BitVec.ofNat 32 off).toNat = b.toNat + off) (hle : off + len ≤ tot) :
    InBoot0RomSpan (b + BitVec.ofNat 32 off) len :=
  ⟨hTo ▸ Nat.le_trans hR.1 (Nat.le_add_right _ _),
   hTo ▸ Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle _) hR.2⟩

private theorem cl_absurd_le4 {m : Nat} (h : m + 1 + 1 + 1 + 1 + 1 ≤ 4) : False :=
  Nat.not_lt.mpr h (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 5 m))

private theorem cl_absurd_le2 {m : Nat} (h : m + 1 + 1 + 1 ≤ 2) : False :=
  Nat.not_lt.mpr h (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 m))

private theorem cl_loadInt_of_at {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hAt : ∀ i < n, ∃ b : UInt8, dmem.get? (addr + BitVec.ofNat 32 i) = some b) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hBytes : ∃ bs : List UInt8, Mem.loadBytes dmem addr n = some bs := by
    rw [LeanQbe.T.mem_loadBytes_def]
    suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
        ∃ bs : List UInt8,
          (l.map (fun i => dmem.get? (addr + BitVec.ofNat 32 i))).mapM id = some bs from
      this (List.range n) (fun i hi => List.mem_range.mp hi)
    intro l hl; induction l with
    | nil => exact ⟨[], rfl⟩
    | cons a t ih =>
      obtain ⟨b, hb⟩ := hAt a (hl a (by simp))
      obtain ⟨bs, hbs⟩ := ih (fun i hi => hl i (by simp [hi]))
      exact ⟨b :: bs, by
        simp only [List.map_cons, List.mapM_cons, id_eq, hb, hbs, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some]⟩
  obtain ⟨bs, hbs⟩ := hBytes
  exact ⟨Int.ofBytes bs, by rw [LeanQbe.T.mem_loadInt_def, hbs]; rfl⟩

private theorem cl_boot0_step_avoids {env : MmioEnv 32} {s0 s1 : MmioState 32} {pc : BitVec 32}
    (hPc : s0.mach.pc = pc64 pc) (hAv : isCryptoPcB pc = true) (hStep : Boot0Step env s0 s1) :
    Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 1 s0 s1 := by
  refine ⟨.step hStep (.refl (cfg := bao1xCfg) s1), fun j hj sj hsj => ?_⟩
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hj0
  have hEq := MmioByteSteps.deterministic hsj (.refl (cfg := bao1xCfg) s0)
  subst hEq; unfold pc32; rw [hPc, pc32_pc64]; exact hAv

private theorem cl_loadInt_sram {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hSram : SramMapped dmem) (hSpan : InSramSpan addr n) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hNw : addr.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt hSpan.2 cl_sram_top_lt
  exact cl_loadInt_of_at fun i hi => by
    have hT := bv32_add_toNat_no_wrap (a := addr) (k := i)
      (Nat.lt_trans (Nat.add_lt_add_left hi _) hNw)
    exact hSram _ (hT ▸ Nat.le_trans hSpan.1 (Nat.le_add_right _ _))
      (hT ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hSpan.2)

private theorem cl_loadInt_rom {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    (hInv : FiveCoreRealMemInv x dmem) (hSpan : InBoot0RomSpan addr n) :
    ∃ raw : Int, Mem.loadInt dmem addr n = some raw := by
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
  have hNwR : addr.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt hSpan.2 cl_rom_top_lt
  exact cl_loadInt_of_at fun i hi => by
    have hT := bv32_add_toNat_no_wrap (a := addr) (k := i)
      (Nat.lt_trans (Nat.add_lt_add_left hi _) hNwR)
    let off := addr.toNat + i - 0x6000_0000
    have hGe0 : 0x6000_0000 ≤ addr.toNat + i := Nat.le_trans hSpan.1 (Nat.le_add_right _ _)
    have hOff : off < bao1xBoot0Size :=
      Nat.sub_lt_left_of_lt_add hGe0
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.add_comm _ _ ▸ hSpan.2))
    have hOffB0 : BOOT0_START.toNat + off < 2 ^ 32 := by
      rw [hB0]; exact Nat.lt_trans (Nat.add_lt_add_left hOff _) cl_rom_top_lt
    have hEqA : BOOT0_START + BitVec.ofNat 32 off = addr + BitVec.ofNat 32 i := by
      apply BitVec.eq_of_toNat_eq
      rw [bv32_add_toNat_no_wrap hOffB0, hB0, hT, Nat.add_sub_of_le hGe0]
    have hLd := hInv.1.2.1 off hOff
    rw [hEqA, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hLd
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
      List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind] at hLd
    cases hg : dmem.get? (addr + BitVec.ofNat 32 i) with
    | none => rw [hg] at hLd; simp at hLd
    | some b => exact ⟨b, rfl⟩

private theorem cl_storeInt_get?_out {dmem : Mem 32} {addr a : BitVec 32} {n : Nat} {v : Int}
    (hNw : addr.toNat + n < 2 ^ 32)
    (hOut : a.toNat < addr.toNat ∨ addr.toNat + n ≤ a.toNat) :
    (Mem.storeInt dmem addr n v).get? a = dmem.get? a := by
  rw [LeanQbe.T.mem_storeInt_def]
  exact storeBytes_get?_outside
    (by rw [Int.toBytes_length]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n _) hNw))
    (fun j hj hEq => by
      rw [Int.toBytes_length] at hj
      have hN := congrArg BitVec.toNat hEq
      rw [bv32_add_toNat_no_wrap (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)] at hN
      exact cl_ne_of_out hOut hj hN)

private theorem cl_storeInt_inv {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {n : Nat}
    {v : Int} (hInv : FiveCoreRealMemInv x dmem) (hSpan : InSramSpan addr n)
    (_hn : 0 < n) :
    FiveCoreRealMemInv x (Mem.storeInt dmem addr n v) ∧
    NonSramEq dmem (Mem.storeInt dmem addr n v) := by
  have hNw : addr.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt hSpan.2 cl_sram_top_lt
  have hNs : NonSramEq dmem (Mem.storeInt dmem addr n v) := fun a hOut =>
    cl_storeInt_get?_out hNw (cl_out_of_sub (cl_out_of_not_in hOut) hSpan.1 hSpan.2)
  have hLay := sram_storeInt_preserves_layout hInv.1 hSpan v
  have hSr : SramMapped (Mem.storeInt dmem addr n v) := fun a h1 h2 => by
    rw [LeanQbe.T.mem_storeInt_def]
    have hLenLe : (Int.toBytes n v).length ≤ 2 ^ 32 := by
      rw [Int.toBytes_length]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n _) hNw)
    by_cases hIn : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + n
    · have hSubLt : a.toNat - addr.toNat < n :=
        Nat.sub_lt_left_of_lt_add hIn.1 (Nat.add_comm _ _ ▸ hIn.2)
      have hEq : a = addr + BitVec.ofNat 32 (a.toNat - addr.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [bv32_add_toNat_no_wrap (Nat.lt_trans (Nat.add_lt_add_left hSubLt _) hNw),
            Nat.add_sub_of_le hIn.1]
      rw [hEq, storeBytes_get?_inside hLenLe (by rw [Int.toBytes_length]; exact hSubLt)]
      exact ⟨_, rfl⟩
    · rw [storeBytes_get?_outside hLenLe (fun j hj hEq => by
        rw [Int.toBytes_length] at hj
        have hN := congrArg BitVec.toNat hEq
        rw [bv32_add_toNat_no_wrap (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)] at hN
        exact cl_ne_of_out (cl_out_of_not_in hIn) hj hN)]
      exact hInv.2.1 a h1 h2
  exact ⟨nonSramEq_preserves_realMemInv hNs hLay hSr hInv, hNs⟩

private theorem cl_isAligned32 {a : BitVec 32} (h : a.toNat % 4 = 0) : isAligned .W32 a = true := by
  unfold isAligned; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]; simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat]; exact h

private def clRegSt (env : MmioEnv 32) (st : MmioState 32) (pc : BitVec 32) (sz : Nat)
    (rd : Reg) (v : BitVec 32) : MmioState 32 :=
  { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
        regs := st.mach.data.regs.set rd v },
      pc64 (pc + BitVec.ofNat 32 sz)⟩
    mmioLog := st.mmioLog, tick := st.tick + 1 }

private theorem cl_req_read (env : MmioEnv 32) (s : MachineState 32) (t : Nat)
    (log : List (MmioEvent 32)) (a b : BitVec 32) (k : Unit → Effects 32) (u : Nat) :
    evalEffectsMmio PrivMode.M env s t log
      (Kraken.require_access Kraken.Effects.require_read_access a b k) u =
    evalEffectsMmio PrivMode.M env s t log (k ()) u := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem cl_req_write (env : MmioEnv 32) (s : MachineState 32) (t : Nat)
    (log : List (MmioEvent 32)) (a b : BitVec 32) (k : Unit → Effects 32) (u : Nat) :
    evalEffectsMmio PrivMode.M env s t log
      (Kraken.require_access Kraken.Effects.require_write_access a b k) u =
    evalEffectsMmio PrivMode.M env s t log (k ()) u := by
  unfold Kraken.require_access; dsimp only; split <;> rfl

private theorem cl_step_lw (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.LW rd ⟨breg, .int64 imm⟩⟩))
    (hAl : isAligned .W32 (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true)
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 4 = some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set rd (BitVec.ofInt 32 raw) :=
  ⟨clRegSt env st pc sz rd (BitVec.ofInt 32 raw), boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp! MachineData.load
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, evalEffectsMmio]
    rw [hAl]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [cl_req_read, hRaw]; simp only [evalEffectsMmio, pc64_add_nat, BitVec.signExtend_eq]),
    rfl, rfl, rfl, rfl⟩

private theorem cl_step_sw (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩))
    (hAl : isAligned .W32 (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true)
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 4 = some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = Mem.storeInt st.mach.data.dmem
        (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4
        (st.mach.data.regs.get rs2).toInt :=
  ⟨{ mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
        dmem := Mem.storeInt st.mach.data.dmem
          (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4
          (st.mach.data.regs.get rs2).toInt }, pc64 (pc + BitVec.ofNat 32 sz)⟩
     mmioLog := st.mmioLog, tick := st.tick + 1 },
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MemWidth.bytes, MemWidth.bits,
      evalEffectsMmio]
    rw [hAl]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [cl_req_write, hRaw]; simp only [evalEffectsMmio, pc64_add_nat]; rfl),
   rfl, rfl, rfl, rfl⟩

private theorem cl_step_sb (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {raw : Int}
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.SB rs2 ⟨breg, .int64 imm⟩⟩))
    (hRaw : Mem.loadInt st.mach.data.dmem (st.mach.data.regs.get breg +
      imm.toBitVec.setWidth 32) 1 = some raw) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = Mem.storeInt st.mach.data.dmem
        (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 1
        ((st.mach.data.regs.get rs2).setWidth 8).toInt :=
  ⟨{ mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick }
        dmem := Mem.storeInt st.mach.data.dmem
          (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 1
          ((st.mach.data.regs.get rs2).setWidth 8).toInt }, pc64 (pc + BitVec.ofNat 32 sz)⟩
     mmioLog := st.mmioLog, tick := st.tick + 1 },
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg, MemWidth.bytes, MemWidth.bits,
      isAligned, evalEffectsMmio]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [cl_req_write, hRaw]; simp only [evalEffectsMmio, pc64_add_nat]),
   rfl, rfl, rfl, rfl⟩

private theorem cl_step_addi (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd r1 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.ADDI rd r1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get r1 + imm.toBitVec.setWidth 32) :=
  ⟨clRegSt env st pc sz rd (st.mach.data.regs.get r1 + imm.toBitVec.setWidth 32),
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
    rw [pc64_add_nat]), rfl, rfl, rfl, rfl⟩

private theorem cl_step_br (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {op : Operation} {imm : Int64} {cond : Bool}
    (hPc : st.mach.pc = pc64 pc) (hd : boot0FetchDecode pc = some (sz, ⟨op⟩))
    (hAl : (if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz).toNat % 2 = 0)
    (hOp : (∃ r1 r2,
      op = .BEQ r1 r2 (.int64 imm) ∧
      (st.mach.data.regs.get r1 == st.mach.data.regs.get r2) = cond) ∨
           (∃ r1 r2,
             op = .BNE r1 r2 (.int64 imm) ∧
             (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) = cond) ∨
           (∃ r1 r2,
             op = .BLTU r1 r2 (.int64 imm) ∧
             (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) = cond) ∨
           (∃ r1 r2,
             op = .BGEU r1 r2 (.int64 imm) ∧
             (!(st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2)) = cond)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs := by
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (if cond then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz)⟩
      mmioLog := st.mmioLog, tick := st.tick + 1 }
  refine ⟨st', boot0Step_of_eval hPc hd (fun uCause => by
    rcases hOp with ⟨r1, r2, rfl, hC⟩ | ⟨r1, r2, rfl, hC⟩ | ⟨r1, r2, rfl, hC⟩ | ⟨r1, r2, rfl, hC⟩
    all_goals
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Config.ialign, Config.rv32imacM,
        Xlen.bits, bao1xCfg]
      cases cond
      · simp only [Bool.false_eq_true, ↓reduceIte, pc64_add_nat] at hC ⊢
        try rw [hC]
        try (have hU : (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) = true := by
               cases h : (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) <;> simp_all
             rw [hU])
        simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [↓reduceIte] at hAl ⊢
        try rw [hC]
        try (have hU : (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) = false := by
               cases h : (st.mach.data.regs.get r1).ult (st.mach.data.regs.get r2) <;> simp_all
             rw [hU])
        rw [pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte, pc64]; rfl),
    rfl, rfl, rfl, rfl⟩

private theorem cl_step_add (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd r1 r2 : Reg} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.ADD rd r1 r2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get r1 + st.mach.data.regs.get r2) :=
  ⟨clRegSt env st pc sz rd (st.mach.data.regs.get r1 + st.mach.data.regs.get r2),
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
    rw [pc64_add_nat]), rfl, rfl, rfl, rfl⟩

private theorem cl_step_sub (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd r1 r2 : Reg} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.SUB rd r1 r2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get r1 - st.mach.data.regs.get r2) :=
  ⟨clRegSt env st pc sz rd (st.mach.data.regs.get r1 - st.mach.data.regs.get r2),
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
    rw [pc64_add_nat]), rfl, rfl, rfl, rfl⟩

private theorem cl_step_andi (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd r1 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.ANDI rd r1 (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get r1 &&& imm.toBitVec.setWidth 32) :=
  ⟨clRegSt env st pc sz rd (st.mach.data.regs.get r1 &&& imm.toBitVec.setWidth 32),
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
    rw [pc64_add_nat]), rfl, rfl, rfl, rfl⟩

private theorem cl_step_lui (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.LUI rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12) :=
  ⟨clRegSt env st pc sz rd ((imm.toBitVec.setWidth 32) <<< 12),
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
    rw [BitVec.signExtend_eq, pc64_add_nat]), rfl, rfl, rfl, rfl⟩

private theorem cl_step_mul (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd r1 r2 : Reg} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.MUL rd r1 r2⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (st.mach.data.regs.get r1 * st.mach.data.regs.get r2) :=
  ⟨clRegSt env st pc sz rd (st.mach.data.regs.get r1 * st.mach.data.regs.get r2),
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
      Config.hasM, Config.rv32imacM, bao1xCfg]
    rw [pc64_add_nat]), rfl, rfl, rfl, rfl⟩

private theorem cl_step_auipc (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rd : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.AUIPC rd (.int64 imm)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs =
        st.mach.data.regs.set rd (pc + ((imm.toBitVec.setWidth 32) <<< 12)) :=
  ⟨clRegSt env st pc sz rd (pc + ((imm.toBitVec.setWidth 32) <<< 12)),
   boot0Step_of_eval hPc hd (fun _ => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, bao1xCfg]
    rw [pc64_add_nat, pc32_pc64, BitVec.signExtend_eq]), rfl, rfl, rfl, rfl⟩

private theorem cl_step_jal (env : MmioEnv 32) {st : MmioState 32} {pc tgt : BitVec 32} {sz : Nat}
    {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.JAL .x0 (.int64 imm)⟩))
    (hTgt : pc + imm.toBitVec.setWidth 32 = tgt) (hAl : tgt.toNat % 2 = 0) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 tgt ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs :=
  ⟨_, boot0Step_jal hPc hd hTgt hAl, rfl, rfl, rfl,
    regFile_set_x0 st.mach.data.regs (pc + BitVec.ofNat 32 sz)⟩

private theorem cl_and3_zero {v : BitVec 32} (h : v.toNat % 4 = 0) :
    (v &&& (3 : Int64).toBitVec.setWidth 32) = 0#32 := by
  change v &&& 3#32 = 0#32
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
  change v.toNat &&& 3 = 0
  have h1 : (v.toNat &&& (2 ^ 2 - 1)) = v.toNat % 2 ^ 2 := Nat.and_two_pow_sub_one_eq_mod v.toNat 2
  simpa using h1.trans h

private theorem cl_and_neg4 {v : BitVec 32} (h : v.toNat % 4 = 0) :
    (v &&& (-4 : Int64).toBitVec.setWidth 32) = v := by
  change v &&& 0xFFFF_FFFC#32 = v
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
  have hMask : (0xFFFF_FFFC#32 : BitVec 32).toNat = 0xFFFF_FFFC := by decide
  rw [hMask]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi0 : i = 0
  · subst hi0; simp only [Nat.testBit_zero]
    have h2 : v.toNat % 2 = 0 := by rw [← Nat.mod_mod_of_dvd v.toNat (by decide : 2 ∣ 4), h]
    simp [h2]
  · by_cases hi1 : i = 1
    · subst hi1; simp only [Nat.testBit_succ, Nat.testBit_zero]
      have h2 : (v.toNat / 2) % 2 = 0 := by
        have hq := Nat.div_add_mod v.toNat 4; rw [h, Nat.add_zero] at hq
        rw [← hq, show 4 * (v.toNat / 4) = 2 * (2 * (v.toNat / 4)) from by rw [← Nat.mul_assoc],
            Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
      simp [h2]
    · by_cases hi32 : i < 32
      · have ht : ∀ j : Fin 32, j.val ≠ 0 → j.val ≠ 1 → (0xFFFF_FFFC : Nat).testBit j.val = true :=
          by
          decide
        rw [ht ⟨i, hi32⟩ hi0 hi1, Bool.and_true]
      · have hl : v.toNat.testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi32)))
        rw [hl, Bool.false_and]

private theorem cl_neg_mod4 {v : BitVec 32} (h : v.toNat % 4 = 0) : (0#32 - v).toNat % 4 = 0 := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32)]
  have hq := Nat.div_add_mod v.toNat 4; rw [h, Nat.add_zero] at hq
  rw [← hq, show (2 ^ 32 : Nat) = 4 * 2 ^ 30 from rfl, ← Nat.mul_sub, Nat.mul_mod_right]

private theorem cl_ra_even {ra : BitVec 32} (h : ra.toNat % 2 = 0) : (ra &&& ~~~1#32) = ra := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
  have hMask : (~~~(1#32 : BitVec 32)).toNat = 0xFFFF_FFFE := by decide
  rw [hMask]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi : i = 0
  · subst hi; simp [Nat.testBit_zero, h]
  · by_cases hi32 : i < 32
    · have ht : ∀ j : Fin 32, j.val ≠ 0 → (0xFFFF_FFFE : Nat).testBit j.val = true := by decide
      rw [ht ⟨i, hi32⟩ hi, Bool.and_true]
    · have hl : ra.toNat.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ra.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi32)))
      rw [hl, Bool.false_and]

private theorem cl_storeInt_loadInt_same {dmem : Mem 32} {addr : BitVec 32} {w : BitVec 32} :
    Mem.loadInt (Mem.storeInt dmem addr 4 w.toInt) addr 4 = some (w.toNat : Int) := by
  rw [mem_loadInt_storeInt_self (by decide), ofBytes_toBytes]; congr 1
  unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
  have hMod : (w.toNat : Int) % (2 ^ (8 * 4) : Int) = (w.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr w.isLt)
  split
  · exact hMod
  · rw [show (2 ^ (8 * 4) : Int) = ((2 ^ 32 : Nat) : Int) from rfl, Int.sub_emod_right]; exact hMod

private theorem cl_loadInt_of_agree {d1 d2 : Mem 32} {addr : BitVec 32} {n : Nat}
    (hAg : ∀ i < n, d2.get? (addr + BitVec.ofNat 32 i) = d1.get? (addr + BitVec.ofNat 32 i)) :
    Mem.loadInt d2 addr n = Mem.loadInt d1 addr n := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
  rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
  apply List.map_congr_left; intro i hi; exact hAg i (List.mem_range.mp hi)

private theorem cl_tree4_get_leaf {α : Type} (v : α) : ∀ (d idx : Nat),
    (Tree4.leaf v).get d idx = v
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem cl_b_tr {env : MmioEnv 32} {n1 n2 : Nat} {s0 s1 s2 : MmioState 32}
    (h1 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n1 s0 s1)
    (h2 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n2 s1 s2) :
    Boot0StepsAvoids env (fun p => isCryptoPcB p = true) (n1 + n2) s0 s2 :=
  boot0StepsAvoids_trans h1 h2

/-! ## 3. Aligned `memcpy` (`0x6001_3df4`) & Aligned `memset` (`0x6001_3dfc`) Avoidance Proofs -/

private theorem cl_memcpy_word_loop (env : MmioEnv 32) {x : BitVec 32}
    (spBase dst src : BitVec 32) (nWords : Nat)
    (hDstAl : dst.toNat % 4 = 0) (hDstSram : InSramSpan dst (4 * nWords))
    (hSrcAl : src.toNat % 4 = 0)
    (hSrcOk : InSramSpan src (4 * nWords) ∨ InBoot0RomSpan src (4 * nWords))
    (_hDisj : SpansDisj dst (4 * nWords) spBase 16) :
    ∀ (k : Nat) (st : MmioState 32),
      0 < k → k ≤ nWords →
      FiveCoreRealMemInv x st.mach.data.dmem →
      st.mach.pc = pc64 0x6001_3eb4#32 →
      st.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (nWords - k)) →
      st.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (nWords - k)) →
      st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) →
      ∃ st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) (5 * k) st st' ∧
        st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        st'.mach.pc = pc64 0x6001_3ec2#32 ∧
        (∀ r, r ≠ .a5 → r ≠ .t6 → r ≠ .a2 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + 4 * nWords ≤ a.toNat) →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  have hd0 : boot0FetchDecode 0x6001_3eb4#32 = some (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd1 : boot0FetchDecode 0x6001_3eb6#32 = some (4, ⟨.SW .a5 ⟨.t6, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd2 : boot0FetchDecode 0x6001_3eba#32 = some (2, ⟨.ADDI .t6 .t6 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd3 : boot0FetchDecode 0x6001_3ebc#32 = some (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd4 : boot0FetchDecode 0x6001_3ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDstNw : dst.toNat + 4 * nWords < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 cl_sram_top_lt
  have hSrcNw : src.toNat + 4 * nWords < 2 ^ 32 := by
    rcases hSrcOk with hS | hR
    · exact Nat.lt_of_le_of_lt hS.2 cl_sram_top_lt
    · exact Nat.lt_of_le_of_lt hR.2 cl_rom_top_lt
  intro k; induction k with
  | zero => intro _ hPos; exact absurd hPos (Nat.lt_irrefl 0)
  | succ m ih =>
    intro st _ hLe hInv hPc hT6 hA2 hA3
    have hOffLe : 4 * (nWords - (m + 1)) + 4 ≤ 4 * nWords := cl_sub_le4 hLe
    have hOffLe0 : 4 * (nWords - (m + 1)) ≤ 4 * nWords :=
      Nat.le_trans (Nat.le_add_right _ 4) hOffLe
    have hSrcCurTo : (src + BitVec.ofNat 32 (4 * (nWords - (m + 1)))).toNat =
        src.toNat + 4 * (nWords - (m + 1)) :=
      bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe0 _) hSrcNw)
    have hDstCurTo : (dst + BitVec.ofNat 32 (4 * (nWords - (m + 1)))).toNat =
        dst.toNat + 4 * (nWords - (m + 1)) :=
      bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe0 _) hDstNw)
    have hRawSrc : ∃ raw, Mem.loadInt st.mach.data.dmem
        (st.mach.data.regs.get .a2 + (0 : Int64).toBitVec.setWidth 32) 4 = some raw := by
      rw [hA2, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      rcases hSrcOk with hS | hR
      · exact cl_loadInt_sram hInv.2.1 (cl_sram_sub hS hSrcCurTo hOffLe)
      · exact cl_loadInt_rom hInv (cl_rom_sub hR hSrcCurTo hOffLe)
    obtain ⟨rawS, hRawS⟩ := hRawSrc
    have hAlS : isAligned .W32 (st.mach.data.regs.get .a2 + (0 : Int64).toBitVec.setWidth 32) =
      true := by
      rw [hA2, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact cl_isAligned32 (by rw [hSrcCurTo, Nat.add_mod, hSrcAl, Nat.mul_mod_right])
    obtain ⟨s1, hSt1, hL1, hPc1, hD1, hR1⟩ := cl_step_lw env hPc hd0 hAlS hRawS
    have hT6_1 : s1.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (nWords - (m + 1))) := by
      rw [hR1, regFile_get_set_of_ne _ (by decide), hT6]
    have hDstSpan1 : InSramSpan (dst + BitVec.ofNat 32 (4 * (nWords - (m + 1)))) 4 :=
      cl_sram_sub hDstSram hDstCurTo hOffLe
    obtain ⟨rawD, hRawD⟩ := cl_loadInt_sram (hD1.symm ▸ hInv.2.1) hDstSpan1
    have hAlD : isAligned .W32 (s1.mach.data.regs.get .t6 + (0 : Int64).toBitVec.setWidth 32) =
      true := by
      rw [hT6_1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact cl_isAligned32 (by rw [hDstCurTo, Nat.add_mod, hDstAl, Nat.mul_mod_right])
    obtain ⟨s2, hSt2, hL2, hPc2, hR2, hD2⟩ := cl_step_sw env hPc1 hd1 hAlD
      (by
        rw [hT6_1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero]; exact hRawD)
    have hD2' : s2.mach.data.dmem =
        Mem.storeInt st.mach.data.dmem (dst + BitVec.ofNat 32 (4 * (nWords - (m + 1)))) 4
          (s1.mach.data.regs.get .a5).toInt := by
      rw [hD2, hD1, hT6_1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    obtain ⟨hInv2, hNs2⟩ := cl_storeInt_inv hInv hDstSpan1 (by decide)
    rw [← hD2'] at hInv2 hNs2
    obtain ⟨s3, hSt3, hL3, hPc3, hD3, hR3⟩ := cl_step_addi env hPc2 hd2
    obtain ⟨s4, hSt4, hL4, hPc4, hD4, hR4⟩ := cl_step_addi env hPc3 hd3
    have hT6_4 : s4.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (nWords - m)) := by
      rw [hR4, regFile_get_set_of_ne _ (by decide), hR3, regFile_get_set_same _ (by decide),
          hR2, hT6_1, BitVec.add_assoc,
            show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl,
          ← BitVec.ofNat_add, cl_sub_step4 hLe]
    have hA2_4 : s4.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (nWords - m)) := by
      rw [hR4, regFile_get_set_same _ (by decide), hR3, regFile_get_set_of_ne _ (by decide),
          hR2, hR1, regFile_get_set_of_ne _ (by decide), hA2, BitVec.add_assoc,
          show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
          cl_sub_step4 hLe]
    have hA3_4 : s4.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) := by
      rw [hR4, regFile_get_set_of_ne _ (by decide), hR3, regFile_get_set_of_ne _ (by decide),
          hR2, hR1, regFile_get_set_of_ne _ (by decide), hA3]
    have hUlt4 : (s4.mach.data.regs.get .t6).ult (s4.mach.data.regs.get .a3) = decide (0 < m) := by
      rw [hT6_4, hA3_4, BitVec.ult,
        bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)) _) hDstNw),
        bv32_add_toNat_no_wrap hDstNw]
      simp only [decide_eq_decide]; exact cl_mul4_sub_lt hLe
    obtain ⟨s5, hSt5, hL5, hPc5, hD5, hR5⟩ := cl_step_br env hPc4 hd4
      (cond := decide (0 < m))
      (by
        cases m with
        | zero => decide
        | succ _ => simp only [decide_eq_true (Nat.succ_pos _), ↓reduceIte]; decide)
      (Or.inr (Or.inr (Or.inl ⟨.t6, .a3, rfl, hUlt4⟩)))
    have hB5 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 5 st s5 := by
      have b1 := cl_boot0_step_avoids hPc (by decide) hSt1
      have b2 := cl_boot0_step_avoids hPc1 (by decide) hSt2
      have b3 := cl_boot0_step_avoids hPc2 (by decide) hSt3
      have b4 := cl_boot0_step_avoids hPc3 (by decide) hSt4
      have b5 := cl_boot0_step_avoids hPc4 (by decide) hSt5
      exact boot0StepsAvoids_trans b1 (boot0StepsAvoids_trans b2
        (boot0StepsAvoids_trans b3 (boot0StepsAvoids_trans b4 b5)))
    have hPres5 : ∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + 4 * nWords ≤ a.toNat) →
        s5.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
      rw [hD5, hD4, hD3, hD2']
      exact cl_storeInt_get?_out (Nat.lt_of_le_of_lt hDstSpan1.2 cl_sram_top_lt)
        (hDstCurTo ▸ cl_out_of_sub hOut (Nat.le_add_right _ _)
          (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hOffLe _))
    have hReg5 : ∀ r,
      r ≠ .a5 → r ≠ .t6 → r ≠ .a2 → s5.mach.data.regs.get r = st.mach.data.regs.get r := by
      intro r hr1 hr2 hr3
      rw [hR5, hR4, regFile_get_set_of_ne _ hr3.symm, hR3, regFile_get_set_of_ne _ hr2.symm, hR2,
        hR1,
          regFile_get_set_of_ne _ hr1.symm]
    cases m with
    | zero =>
      refine ⟨s5, hB5, by rw [hL5, hL4, hL3, hL2, hL1], by rw [hD5, hD4, hD3]; exact hInv2,
        by rw [hD5, hD4, hD3]; exact hNs2, hPc5, hReg5, hPres5⟩
    | succ m' =>
      have hPc5' : s5.mach.pc = pc64 0x6001_3eb4#32 := by
        simpa [decide_eq_true (Nat.succ_pos m')] using hPc5
      obtain ⟨sEnd, hBRest, hLRest, hInvE, hNsE, hPcE, hRegE, hPresE⟩ :=
        ih s5 (Nat.succ_pos m') (Nat.le_of_succ_le hLe) (by rw [hD5, hD4, hD3]; exact hInv2) hPc5'
          (by rw [hR5]; exact hT6_4) (by rw [hR5]; exact hA2_4) (by rw [hR5]; exact hA3_4)
      have hBAll := boot0StepsAvoids_trans hB5 hBRest
      rw [Nat.add_comm 5, ← Nat.mul_succ] at hBAll
      exact ⟨sEnd, hBAll, hLRest.trans (by rw [hL5, hL4, hL3, hL2, hL1]), hInvE,
        nonSramEq_trans (by rw [hD5, hD4, hD3]; exact hNs2) hNsE, hPcE,
        fun r hr1 hr2 hr3 => (hRegE r hr1 hr2 hr3).trans (hReg5 r hr1 hr2 hr3),
        fun a hOut => (hPresE a hOut).trans (hPres5 a hOut)⟩

private theorem cl_memset_word_loop (env : MmioEnv 32) {x : BitVec 32}
    (dst : BitVec 32) (nWords : Nat)
    (hDstAl : dst.toNat % 4 = 0) (hDstSram : InSramSpan dst (4 * nWords)) :
    ∀ (k : Nat) (st : MmioState 32),
      0 < k → k ≤ nWords →
      FiveCoreRealMemInv x st.mach.data.dmem →
      st.mach.pc = pc64 0x6001_3e3e#32 →
      st.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * (nWords - k)) →
      st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) →
      ∃ st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) (3 * k) st st' ∧
        st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        st'.mach.pc = pc64 0x6001_3e46#32 ∧
        (∀ r, r ≠ .a4 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + 4 * nWords ≤ a.toNat) →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  have hd0 : boot0FetchDecode 0x6001_3e3e#32 = some (2, ⟨.SW .a5 ⟨.a4, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd1 : boot0FetchDecode 0x6001_3e40#32 = some (2, ⟨.ADDI .a4 .a4 (.int64 4)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd2 : boot0FetchDecode 0x6001_3e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDstNw : dst.toNat + 4 * nWords < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 cl_sram_top_lt
  intro k; induction k with
  | zero => intro _ hPos; exact absurd hPos (Nat.lt_irrefl 0)
  | succ m ih =>
    intro st _ hLe hInv hPc hA4 hA3
    have hOffLe : 4 * (nWords - (m + 1)) + 4 ≤ 4 * nWords := cl_sub_le4 hLe
    have hCurTo : (dst + BitVec.ofNat 32 (4 * (nWords - (m + 1)))).toNat =
        dst.toNat + 4 * (nWords - (m + 1)) :=
      bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 4) hOffLe) _) hDstNw)
    have hSpan1 : InSramSpan (dst + BitVec.ofNat 32 (4 * (nWords - (m + 1)))) 4 :=
      cl_sram_sub hDstSram hCurTo hOffLe
    obtain ⟨rawD, hRawD⟩ := cl_loadInt_sram hInv.2.1 hSpan1
    have hAlD : isAligned .W32 (st.mach.data.regs.get .a4 + (0 : Int64).toBitVec.setWidth 32) =
      true := by
      rw [hA4, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      exact cl_isAligned32 (by rw [hCurTo, Nat.add_mod, hDstAl, Nat.mul_mod_right])
    obtain ⟨s1, hSt1, hL1, hPc1, hR1, hD1⟩ := cl_step_sw env hPc hd0 hAlD
      (by
        rw [hA4, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero]; exact hRawD)
    have hD1' : s1.mach.data.dmem =
        Mem.storeInt st.mach.data.dmem (dst + BitVec.ofNat 32 (4 * (nWords - (m + 1)))) 4
          (st.mach.data.regs.get .a5).toInt := by
      rw [hD1, hA4, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    obtain ⟨hInv1, hNs1⟩ := cl_storeInt_inv hInv hSpan1 (by decide)
    rw [← hD1'] at hInv1 hNs1
    obtain ⟨s2, hSt2, hL2, hPc2, hD2, hR2⟩ := cl_step_addi env hPc1 hd1
    have hA4_2 : s2.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * (nWords - m)) := by
      rw [hR2, regFile_get_set_same _ (by decide), hR1, hA4, BitVec.add_assoc,
          show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add,
          cl_sub_step4 hLe]
    have hA3_2 : s2.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) := by
      rw [hR2, regFile_get_set_of_ne _ (by decide), hR1, hA3]
    have hUlt2 : (s2.mach.data.regs.get .a4).ult (s2.mach.data.regs.get .a3) = decide (0 < m) := by
      rw [hA4_2, hA3_2, BitVec.ult,
        bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)) _) hDstNw),
        bv32_add_toNat_no_wrap hDstNw]
      simp only [decide_eq_decide]; exact cl_mul4_sub_lt hLe
    obtain ⟨s3, hSt3, hL3, hPc3, hD3, hR3⟩ := cl_step_br env hPc2 hd2
      (cond := decide (0 < m))
      (by
        cases m with
        | zero => decide
        | succ _ => simp only [decide_eq_true (Nat.succ_pos _), ↓reduceIte]; decide)
      (Or.inr (Or.inr (Or.inl ⟨.a4, .a3, rfl, hUlt2⟩)))
    have hB3 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 3 st s3 :=
      boot0StepsAvoids_trans (cl_boot0_step_avoids hPc (by decide) hSt1)
        (boot0StepsAvoids_trans (cl_boot0_step_avoids hPc1 (by decide) hSt2)
          (cl_boot0_step_avoids hPc2 (by decide) hSt3))
    have hPres3 : ∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + 4 * nWords ≤ a.toNat) →
        s3.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
      rw [hD3, hD2, hD1']
      exact cl_storeInt_get?_out (Nat.lt_of_le_of_lt hSpan1.2 cl_sram_top_lt)
        (hCurTo ▸ cl_out_of_sub hOut (Nat.le_add_right _ _)
          (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hOffLe _))
    have hReg3 : ∀ r, r ≠ .a4 → s3.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
      rw [hR3, hR2, regFile_get_set_of_ne _ hr.symm, hR1]
    cases m with
    | zero =>
      refine ⟨s3, hB3, by rw [hL3, hL2, hL1], by rw [hD3, hD2]; exact hInv1,
        by rw [hD3, hD2]; exact hNs1, hPc3, hReg3, hPres3⟩
    | succ m' =>
      have hPc3' : s3.mach.pc = pc64 0x6001_3e3e#32 := by
        simpa [decide_eq_true (Nat.succ_pos m')] using hPc3
      obtain ⟨sEnd, hBRest, hLRest, hInvE, hNsE, hPcE, hRegE, hPresE⟩ :=
        ih s3 (Nat.succ_pos m') (Nat.le_of_succ_le hLe) (by rw [hD3, hD2]; exact hInv1) hPc3'
          (by rw [hR3]; exact hA4_2) (by rw [hR3]; exact hA3_2)
      have hBAll := boot0StepsAvoids_trans hB3 hBRest
      rw [Nat.add_comm 3, ← Nat.mul_succ] at hBAll
      exact ⟨sEnd, hBAll, hLRest.trans (by rw [hL3, hL2, hL1]), hInvE,
        nonSramEq_trans (by rw [hD3, hD2]; exact hNs1) hNsE, hPcE,
        fun r hr => (hRegE r hr).trans (hReg3 r hr),
        fun a hOut => (hPresE a hOut).trans (hPres3 a hOut)⟩

private theorem cl_memset_byte_loop (env : MmioEnv 32) {x : BitVec 32}
    (dst : BitVec 32) (len : Nat) (hDstSram : InSramSpan dst len) :
    ∀ (k : Nat) (st : MmioState 32),
      0 < k → k ≤ len →
      FiveCoreRealMemInv x st.mach.data.dmem →
      st.mach.pc = pc64 0x6001_3e50#32 →
      st.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (len - k) →
      st.mach.data.regs.get .a2 = BitVec.ofNat 32 k →
      ∃ st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) (4 * k) st st' ∧
        st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        st'.mach.pc = pc64 0x6001_3e5a#32 ∧
        (∀ r, r ≠ .a2 → r ≠ .a3 → st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + len ≤ a.toNat) →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  have hd0 : boot0FetchDecode 0x6001_3e50#32 = some (4, ⟨.SB .a1 ⟨.a3, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd1 : boot0FetchDecode 0x6001_3e54#32 = some (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd2 : boot0FetchDecode 0x6001_3e56#32 = some (2, ⟨.ADDI .a3 .a3 (.int64 1)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd3 : boot0FetchDecode 0x6001_3e58#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hNeg1 : (-1 : Int64).toBitVec.setWidth 32 = 0xFFFF_FFFF#32 := by decide
  have hP1 : (0x6001_3e50#32 + BitVec.ofNat 32 4) = 0x6001_3e54#32 := by decide
  have hP2 : (0x6001_3e54#32 + BitVec.ofNat 32 2) = 0x6001_3e56#32 := by decide
  have hP3 : (0x6001_3e56#32 + BitVec.ofNat 32 2) = 0x6001_3e58#32 := by decide
  have hPcBack : (0x6001_3e58#32 + (-8 : Int64).toBitVec.setWidth 32) = 0x6001_3e50#32 := by decide
  have hPcExit : (0x6001_3e58#32 + BitVec.ofNat 32 2) = 0x6001_3e5a#32 := by decide
  have hDstNw : dst.toNat + len < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 cl_sram_top_lt
  intro k; induction k with
  | zero => intro _ hPos; exact absurd hPos (Nat.lt_irrefl 0)
  | succ m ih =>
    intro st _ hLe hInv hPc hA3 hA2
    have hOffLe : len - (m + 1) + 1 ≤ len := by
      rw [cl_sub_step1 hLe]; exact Nat.sub_le len m
    have hCurTo : (dst + BitVec.ofNat 32 (len - (m + 1))).toNat = dst.toNat + (len - (m + 1)) :=
      bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 1) hOffLe) _) hDstNw)
    have hSpan1 : InSramSpan (dst + BitVec.ofNat 32 (len - (m + 1))) 1 :=
      cl_sram_sub hDstSram hCurTo hOffLe
    obtain ⟨rawD, hRawD⟩ := cl_loadInt_sram hInv.2.1 hSpan1
    obtain ⟨s1, hSt1, hL1, hPc1, hR1, hD1⟩ := cl_step_sb env hPc hd0
      (by
        rw [hA3, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero]; exact hRawD)
    rw [hP1] at hPc1
    have hD1' : s1.mach.data.dmem =
        Mem.storeInt st.mach.data.dmem (dst + BitVec.ofNat 32 (len - (m + 1))) 1
          ((st.mach.data.regs.get .a1).setWidth 8).toInt := by
      rw [hD1, hA3, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    obtain ⟨hInv1, hNs1⟩ := cl_storeInt_inv hInv hSpan1 (by decide)
    rw [← hD1'] at hInv1 hNs1
    obtain ⟨s2, hSt2, hL2, hPc2, hD2, hR2⟩ := cl_step_addi env hPc1 hd1
    rw [hP2] at hPc2
    obtain ⟨s3, hSt3, hL3, hPc3, hD3, hR3⟩ := cl_step_addi env hPc2 hd2
    rw [hP3] at hPc3
    have hA2_3 : s3.mach.data.regs.get .a2 = BitVec.ofNat 32 m := by
      rw [hR3, regFile_get_set_of_ne _ (by decide), hR2, regFile_get_set_same _ (by decide),
          hR1, hA2, hNeg1, BitVec.ofNat_add, BitVec.add_assoc,
          show BitVec.ofNat 32 1 + 0xFFFF_FFFF#32 = 0#32 by decide, BitVec.add_zero]
    have hA3_3 : s3.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (len - m) := by
      rw [hR3, regFile_get_set_same _ (by decide), hR2, regFile_get_set_of_ne _ (by decide),
          hR1, hA3, BitVec.add_assoc,
          show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add,
          cl_sub_step1 hLe]
    have hNe3 : (s3.mach.data.regs.get .a2 != s3.mach.data.regs.get .x0) = decide (0 < m) := by
      rw [hA2_3, regFile_get_x0]
      cases m with
      | zero => rfl
      | succ m' =>
        rw [decide_eq_true (Nat.succ_pos m'), bne_iff_ne]
        intro hEq; have hN := congrArg BitVec.toNat hEq
        have hMLt : m' + 1 < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.le_of_succ_le hLe)
            (Nat.lt_of_le_of_lt (Nat.le_add_left len _) hDstNw)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMLt] at hN
        exact Nat.succ_ne_zero m' hN
    obtain ⟨s4, hSt4, hL4, hPc4, hD4, hR4⟩ := cl_step_br env hPc3 hd3
      (cond := decide (0 < m))
      (by cases m with
          | zero =>
              simp only [show decide (0 < 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              hPcExit]; decide
          | succ _ => simp only [decide_eq_true (Nat.succ_pos _), ↓reduceIte, hPcBack]; decide)
      (Or.inr (Or.inl ⟨.a2, .x0, rfl, hNe3⟩))
    have hB4 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 4 st s4 :=
      boot0StepsAvoids_trans (cl_boot0_step_avoids hPc (by decide) hSt1)
        (boot0StepsAvoids_trans (cl_boot0_step_avoids hPc1 (by decide) hSt2)
          (boot0StepsAvoids_trans (cl_boot0_step_avoids hPc2 (by decide) hSt3)
            (cl_boot0_step_avoids hPc3 (by decide) hSt4)))
    have hPres4 : ∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + len ≤ a.toNat) →
        s4.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
      rw [hD4, hD3, hD2, hD1']
      exact cl_storeInt_get?_out (Nat.lt_of_le_of_lt hSpan1.2 cl_sram_top_lt)
        (hCurTo ▸ cl_out_of_sub hOut (Nat.le_add_right _ _)
          (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hOffLe _))
    have hReg4 : ∀ r, r ≠ .a2 → r ≠ .a3 → s4.mach.data.regs.get r = st.mach.data.regs.get r := by
      intro r hr1 hr2; rw [hR4, hR3, regFile_get_set_of_ne _ hr2.symm, hR2,
        regFile_get_set_of_ne _ hr1.symm, hR1]
    cases m with
    | zero =>
      have hPc4' : s4.mach.pc = pc64 0x6001_3e5a#32 := by
        simpa only [show decide (0 < 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          hPcExit] using hPc4
      refine ⟨s4, hB4, by rw [hL4, hL3, hL2, hL1], by rw [hD4, hD3, hD2]; exact hInv1,
        by rw [hD4, hD3, hD2]; exact hNs1, hPc4', hReg4, hPres4⟩
    | succ m' =>
      have hPc4' : s4.mach.pc = pc64 0x6001_3e50#32 := by
        simpa only [decide_eq_true (Nat.succ_pos m'), ↓reduceIte, hPcBack] using hPc4
      obtain ⟨sEnd, hBRest, hLRest, hInvE, hNsE, hPcE, hRegE, hPresE⟩ :=
        ih s4 (Nat.succ_pos m') (Nat.le_of_succ_le hLe) (by rw [hD4, hD3, hD2]; exact hInv1) hPc4'
          (by rw [hR4]; exact hA3_3) (by rw [hR4]; exact hA2_3)
      have hBAll := boot0StepsAvoids_trans hB4 hBRest
      rw [Nat.add_comm 4, ← Nat.mul_succ] at hBAll
      exact ⟨sEnd, hBAll, hLRest.trans (by rw [hL4, hL3, hL2, hL1]), hInvE,
        nonSramEq_trans (by rw [hD4, hD3, hD2]; exact hNs1) hNsE, hPcE,
        fun r hr1 hr2 => (hRegE r hr1 hr2).trans (hReg4 r hr1 hr2),
        fun a hOut => (hPresE a hOut).trans (hPres4 a hOut)⟩

/-! ## 4. Certified `AvSummarySound` Proofs (`black_box`, `memcpy`, `memset`, `fe_*`, `DECOMP`) -/

public theorem av_black_box_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avBlackBoxSummary :=
  av_prove_summary env (summs := []) avBlackBoxSummary 5 rfl rfl (by decide) (by decide)
    (fun _ h => by cases h) (by decide)

public theorem av_memcpy_aligned_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avMemcpyAlSummary := by
  intro st spBase ra dstOpt hInv hPc hSp hSpAl _ hSpSram hRa hRaAl hArgs
  simp only [avMemcpyAlSummary, ↓reduceIte] at hArgs hPc hSp hSpSram ⊢
  rcases hArgs with ⟨len, hLen16, hLen4, hA2Eq, hDstOpt, hDstAl, hDstSram, hDisj, hSrcAl, hSrcOk⟩
  subst hDstOpt
  let dst := st.mach.data.regs.get .a0
  let src := st.mach.data.regs.get .a1
  have hDstNw : dst.toNat + len < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 cl_sram_top_lt
  have hSpNw : spBase.toNat + 16 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpSram.2 cl_sram_top_lt
  have hLenLt : len < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left len _) hDstNw
  have hLenNat : (BitVec.ofNat 32 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt]
  -- Decode all 26 non-loop instructions
  have h01 : boot0FetchDecode 0x6001_3df4#32 = some (4, ⟨.AUIPC .t1 (.int64 0)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h02 : boot0FetchDecode 0x6001_3df8#32 = some (4, ⟨.JALR .x0 .t1 (.int64 116)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h03 : boot0FetchDecode 0x6001_3e68#32 = some (2, ⟨.ADDI .sp .sp (.int64 (-16))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h04 : boot0FetchDecode 0x6001_3e6a#32 = some (2, ⟨.SW .s0 ⟨.sp, .int64 12⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h05 : boot0FetchDecode 0x6001_3e6c#32 = some (2, ⟨.ADDI .a3 .x0 (.int64 16)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h06 : boot0FetchDecode 0x6001_3e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h07 : boot0FetchDecode 0x6001_3e72#32 = some (4, ⟨.SUB .a3 .x0 .a0⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h08 : boot0FetchDecode 0x6001_3e76#32 = some (4, ⟨.ANDI .a6 .a3 (.int64 3)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h09 : boot0FetchDecode 0x6001_3e7a#32 = some (4, ⟨.ADD .t6 .a0 .a6⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h10 : boot0FetchDecode 0x6001_3e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h11 : boot0FetchDecode 0x6001_3e98#32 = some (4, ⟨.ADD .s0 .a1 .a6⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h12 : boot0FetchDecode 0x6001_3e9c#32 = some (4, ⟨.SUB .a7 .a2 .a6⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h13 : boot0FetchDecode 0x6001_3ea0#32 = some (4, ⟨.ANDI .a4 .a7 (.int64 (-4))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h14 : boot0FetchDecode 0x6001_3ea4#32 = some (4, ⟨.ANDI .a2 .s0 (.int64 3)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h15 : boot0FetchDecode 0x6001_3ea8#32 = some (4, ⟨.ADD .a3 .t6 .a4⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h16 : boot0FetchDecode 0x6001_3eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h17 : boot0FetchDecode 0x6001_3eae#32 = some (4, ⟨.BGEU .t6 .a3 (.int64 20)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h18 : boot0FetchDecode 0x6001_3eb2#32 = some (2, ⟨.ADD .a2 .x0 .s0⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h19 : boot0FetchDecode 0x6001_3ec2#32 = some (4, ⟨.ADD .a1 .s0 .a4⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h20 : boot0FetchDecode 0x6001_3ec6#32 = some (4, ⟨.ANDI .a2 .a7 (.int64 3)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h21 : boot0FetchDecode 0x6001_3eca#32 = some (4, ⟨.ADD .a4 .a3 .a2⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h22 : boot0FetchDecode 0x6001_3ece#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 16)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h23 : boot0FetchDecode 0x6001_3ed2#32 = some (2, ⟨.JAL .x0 (.int64 28)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h24 : boot0FetchDecode 0x6001_3eee#32 = some (2, ⟨.LW .s0 ⟨.sp, .int64 12⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h25 : boot0FetchDecode 0x6001_3ef0#32 = some (2, ⟨.ADDI .sp .sp (.int64 16)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h26 : boot0FetchDecode 0x6001_3ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  -- Execute 01..04 (stub + save s0)
  obtain ⟨s1, st1, l1, pc1, d1, r1⟩ := cl_step_auipc env hPc h01
  obtain ⟨s2, st2, pc2, d2, r2, _, l2, _⟩ := boot0Step_jalr_ex (env := env) (st := s1) pc1 h02
    (tgt := 0x6001_3e68#32)
    (by rw [r1, regFile_get_set_same _ (by decide)]; decide) (by decide)
  rw [regFile_set_x0] at r2
  obtain ⟨s3, st3, l3, pc3, d3, r3⟩ := cl_step_addi env pc2 h03
  have hSp3 : s3.mach.data.regs.get .sp = spBase := by
    rw [r3, regFile_get_set_same _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide), hSp]
    change spBase + 16#32 + 0xFFFF_FFF0#32 = spBase
    rw [BitVec.add_assoc]; simp
  have hSp12To : (spBase + 12#32).toNat = spBase.toNat + 12 :=
    bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hSpNw)
  have hSlotSpan : InSramSpan (spBase + 12#32) 4 :=
    cl_sram_sub hSpSram hSp12To (by decide)
  obtain ⟨rawSp, hRawSp⟩ := cl_loadInt_sram (d3.symm ▸ d2.symm ▸ d1.symm ▸ hInv.2.1) hSlotSpan
  have hAlSp : isAligned .W32 (s3.mach.data.regs.get .sp + (12 : Int64).toBitVec.setWidth 32) =
    true := by
    rw [hSp3]; change isAligned .W32 (spBase + 12#32) = true
    exact cl_isAligned32 (by rw [hSp12To, Nat.add_mod, hSpAl])
  obtain ⟨s4, st4, l4, pc4, r4, d4⟩ := cl_step_sw env pc3 h04 hAlSp (by rw [hSp3]; exact hRawSp)
  have hS0_3 : s3.mach.data.regs.get .s0 = st.mach.data.regs.get .s0 := by
    rw [r3, regFile_get_set_of_ne _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide)]
  have hD4' : s4.mach.data.dmem =
      Mem.storeInt st.mach.data.dmem (spBase + 12#32) 4 (st.mach.data.regs.get .s0).toInt := by
    rw [d4, d3, d2, d1, hSp3, hS0_3]; rfl
  obtain ⟨hInv4, hNs4⟩ := cl_storeInt_inv hInv hSlotSpan (by decide)
  rw [← hD4'] at hInv4 hNs4
  -- Execute 05..10
  obtain ⟨s5, st5, l5, pc5, d5, r5⟩ := cl_step_addi env pc4 h05
  have hUlt5 : (s5.mach.data.regs.get .a2).ult (s5.mach.data.regs.get .a3) = false := by
    rw [r5, regFile_get_set_of_ne _ (by decide), regFile_get_set_same _ (by decide),
        r4, r3, regFile_get_set_of_ne _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide),
        hA2Eq, regFile_get_x0, BitVec.zero_add, BitVec.ult, hLenNat]
    change decide (len < 16) = false; rw [decide_eq_false_iff_not]; exact Nat.not_lt.mpr hLen16
  obtain ⟨s6, st6, l6, pc6, d6, r6⟩ := cl_step_br env pc5 h06 (cond := false) (by decide)
    (Or.inr (Or.inr (Or.inl ⟨.a2, .a3, rfl, hUlt5⟩)))
  obtain ⟨s7, st7, l7, pc7, d7, r7⟩ := cl_step_sub env pc6 h07
  obtain ⟨s8, st8, l8, pc8, d8, r8⟩ := cl_step_andi env pc7 h08
  have hA6_8 : s8.mach.data.regs.get .a6 = 0#32 := by
    rw [r8, regFile_get_set_same _ (by decide), r7, regFile_get_set_same _ (by decide),
        regFile_get_x0, r6, r5, regFile_get_set_of_ne _ (by decide), r4, r3,
        regFile_get_set_of_ne _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide)]
    exact cl_and3_zero (cl_neg_mod4 hDstAl)
  obtain ⟨s9, st9, l9, pc9, d9, r9⟩ := cl_step_add env pc8 h09
  have hA0_9 : s9.mach.data.regs.get .a0 = dst := by
    rw [r9, regFile_get_set_of_ne _ (by decide), r8, regFile_get_set_of_ne _ (by decide),
        r7, regFile_get_set_of_ne _ (by decide), r6, r5, regFile_get_set_of_ne _ (by decide),
        r4, r3, regFile_get_set_of_ne _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide)]
  have hT6_9 : s9.mach.data.regs.get .t6 = dst := by
    rw [r9, regFile_get_set_same _ (by decide), hA6_8, BitVec.add_zero]
    rw [r8, regFile_get_set_of_ne _ (by decide), r7, regFile_get_set_of_ne _ (by decide),
        r6, r5, regFile_get_set_of_ne _ (by decide), r4, r3, regFile_get_set_of_ne _ (by decide),
        r2, r1, regFile_get_set_of_ne _ (by decide)]
  obtain ⟨s10, st10, l10, pc10, d10, r10⟩ := cl_step_br env pc9 h10 (cond := true) (by decide)
    (Or.inr (Or.inr (Or.inr ⟨.a0, .t6, rfl, by rw [hA0_9, hT6_9, BitVec.ult]; simp⟩)))
  -- Execute 11..18
  obtain ⟨s11, st11, l11, pc11, d11, r11⟩ := cl_step_add env pc10 h11
  have hS0_11 : s11.mach.data.regs.get .s0 = src := by
    rw [r11, regFile_get_set_same _ (by decide), r10, r9, regFile_get_set_of_ne _ (by decide),
        regFile_get_set_of_ne _ (by decide), hA6_8, BitVec.add_zero]
    rw [r8, regFile_get_set_of_ne _ (by decide), r7, regFile_get_set_of_ne _ (by decide),
        r6, r5, regFile_get_set_of_ne _ (by decide), r4, r3, regFile_get_set_of_ne _ (by decide),
        r2, r1, regFile_get_set_of_ne _ (by decide)]
  obtain ⟨s12, st12, l12, pc12, d12, r12⟩ := cl_step_sub env pc11 h12
  have hA7_12 : s12.mach.data.regs.get .a7 = BitVec.ofNat 32 len := by
    rw [r12, regFile_get_set_same _ (by decide), r11, regFile_get_set_of_ne _ (by decide),
        regFile_get_set_of_ne _ (by decide), r10, r9, regFile_get_set_of_ne _ (by decide),
        regFile_get_set_of_ne _ (by decide), hA6_8, BitVec.sub_zero]
    rw [r8, regFile_get_set_of_ne _ (by decide), r7, regFile_get_set_of_ne _ (by decide),
        r6, r5, regFile_get_set_of_ne _ (by decide), r4, r3, regFile_get_set_of_ne _ (by decide),
        r2, r1, regFile_get_set_of_ne _ (by decide), hA2Eq]
  obtain ⟨s13, st13, l13, pc13, d13, r13⟩ := cl_step_andi env pc12 h13
  have hA4_13 : s13.mach.data.regs.get .a4 = BitVec.ofNat 32 len := by
    rw [r13, regFile_get_set_same _ (by decide), hA7_12]
    exact cl_and_neg4 (by rw [hLenNat]; exact hLen4)
  obtain ⟨s14, st14, l14, pc14, d14, r14⟩ := cl_step_andi env pc13 h14
  have hA2_14 : s14.mach.data.regs.get .a2 = 0#32 := by
    rw [r14, regFile_get_set_same _ (by decide), r13, regFile_get_set_of_ne _ (by decide),
        r12, regFile_get_set_of_ne _ (by decide), hS0_11]
    exact cl_and3_zero hSrcAl
  obtain ⟨s15, st15, l15, pc15, d15, r15⟩ := cl_step_add env pc14 h15
  have hT6_15 : s15.mach.data.regs.get .t6 = dst := by
    rw [r15, regFile_get_set_of_ne _ (by decide), r14, regFile_get_set_of_ne _ (by decide),
        r13, regFile_get_set_of_ne _ (by decide), r12, regFile_get_set_of_ne _ (by decide),
        r11, regFile_get_set_of_ne _ (by decide), r10, hT6_9]
  have hA3_15 : s15.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 len := by
    rw [r15, regFile_get_set_same _ (by decide), r14, regFile_get_set_of_ne _ (by decide),
        regFile_get_set_of_ne _ (by decide), hA4_13, r13, regFile_get_set_of_ne _ (by decide),
        r12, regFile_get_set_of_ne _ (by decide), r11, regFile_get_set_of_ne _ (by decide),
        r10, hT6_9]
  obtain ⟨s16, st16, l16, pc16, d16, r16⟩ := cl_step_br env pc15 h16 (cond := false) (by decide)
    (Or.inr (Or.inl ⟨.a2, .x0, rfl, by
      rw [r15, regFile_get_set_of_ne _ (by decide), hA2_14, regFile_get_x0]; rfl⟩))
  have hGe16 : (!(s16.mach.data.regs.get .t6).ult (s16.mach.data.regs.get .a3)) = false := by
    rw [r16, hT6_15, hA3_15, BitVec.ult, bv32_add_toNat_no_wrap hDstNw]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) hLen16)
  obtain ⟨s17, st17, l17, pc17, d17, r17⟩ := cl_step_br env pc16 h17 (cond := false) (by decide)
    (Or.inr (Or.inr (Or.inr ⟨.t6, .a3, rfl, hGe16⟩)))
  obtain ⟨s18, st18, l18, pc18, d18, r18⟩ := cl_step_add env pc17 h18
  -- Word copy loop (`nWords = len / 4`)
  let nW := len / 4
  have hNW : 4 * nW = len := by
    have h := Nat.div_add_mod len 4; rw [hLen4, Nat.add_zero] at h; exact h
  have hNwPos : 0 < nW := Nat.div_pos (Nat.le_trans (by decide) hLen16) (by decide)
  have hD18Eq : s18.mach.data.dmem = s4.mach.data.dmem := by
    rw [d18, d17, d16, d15, d14, d13, d12, d11, d10, d9, d8, d7, d6, d5]
  obtain ⟨sL, hBL, lL, hInvL, hNsL, pcL, hRegL, hPresL⟩ :=
    cl_memcpy_word_loop env spBase dst src nW hDstAl (hNW.symm ▸ hDstSram) hSrcAl
      (hNW.symm ▸ hSrcOk) (hNW.symm ▸ hDisj) nW s18 hNwPos (Nat.le_refl _)
      (hD18Eq.symm ▸ hInv4) pc18
      (by rw [r18, regFile_get_set_of_ne _ (by decide), r17, r16, hT6_15]; simp)
      (by rw [r18, regFile_get_set_same _ (by decide), regFile_get_x0, BitVec.zero_add,
              r17, r16, r15, regFile_get_set_of_ne _ (by decide), r14,
                regFile_get_set_of_ne _ (by decide),
              r13, regFile_get_set_of_ne _ (by decide), r12, regFile_get_set_of_ne _ (by decide),
              hS0_11]; simp)
      (by rw [r18, regFile_get_set_of_ne _ (by decide), r17, r16, hA3_15, hNW])
  -- Execute 19..26 (epilogue + restore s0 + ret)
  obtain ⟨s19, st19, l19, pc19, d19, r19⟩ := cl_step_add env pcL h19
  obtain ⟨s20, st20, l20, pc20, d20, r20⟩ := cl_step_andi env pc19 h20
  have hA2_20 : s20.mach.data.regs.get .a2 = 0#32 := by
    rw [r20, regFile_get_set_same _ (by decide), r19, regFile_get_set_of_ne _ (by decide),
        hRegL .a7 (by decide) (by decide) (by decide), r18, regFile_get_set_of_ne _ (by decide),
        r17, r16, r15, regFile_get_set_of_ne _ (by decide), r14,
          regFile_get_set_of_ne _ (by decide),
        r13, regFile_get_set_of_ne _ (by decide), hA7_12]
    exact cl_and3_zero (by rw [hLenNat]; exact hLen4)
  obtain ⟨s21, st21, l21, pc21, d21, r21⟩ := cl_step_add env pc20 h21
  have hA3_21 : s21.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 len := by
    rw [r21, regFile_get_set_of_ne _ (by decide), r20, regFile_get_set_of_ne _ (by decide),
        r19, regFile_get_set_of_ne _ (by decide), hRegL .a3 (by decide) (by decide) (by decide),
        r18, regFile_get_set_of_ne _ (by decide), r17, r16, hA3_15]
  have hA4_21 : s21.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 len := by
    rw [r21, regFile_get_set_same _ (by decide), hA2_20, BitVec.add_zero]
    rw [r20, regFile_get_set_of_ne _ (by decide), r19, regFile_get_set_of_ne _ (by decide),
        hRegL .a3 (by decide) (by decide) (by decide), r18, regFile_get_set_of_ne _ (by decide),
        r17, r16, hA3_15]
  obtain ⟨s22, st22, l22, pc22, d22, r22⟩ := cl_step_br env pc21 h22 (cond := false) (by decide)
    (Or.inr (Or.inr (Or.inl ⟨.a3, .a4, rfl, by rw [hA3_21, hA4_21, BitVec.ult]; simp⟩)))
  obtain ⟨s23, st23, l23, pc23, d23, r23⟩ := cl_step_jal env pc22 h23 (tgt := 0x6001_3eee#32)
    (by decide) (by decide)
  have hSp23 : s23.mach.data.regs.get .sp = spBase := by
    rw [r23, r22, r21, regFile_get_set_of_ne _ (by decide),
      r20, regFile_get_set_of_ne _ (by decide), r19, regFile_get_set_of_ne _ (by decide),
      hRegL .sp (by decide) (by decide) (by decide), r18, regFile_get_set_of_ne _ (by decide),
      r17, r16, r15, regFile_get_set_of_ne _ (by decide), r14, regFile_get_set_of_ne _ (by decide),
      r13, regFile_get_set_of_ne _ (by decide), r12, regFile_get_set_of_ne _ (by decide),
      r11, regFile_get_set_of_ne _ (by decide), r10, r9, regFile_get_set_of_ne _ (by decide),
      r8, regFile_get_set_of_ne _ (by decide), r7, regFile_get_set_of_ne _ (by decide),
      r6, r5, regFile_get_set_of_ne _ (by decide), r4, hSp3]
  have hLoadS0 : Mem.loadInt s23.mach.data.dmem (spBase + 12#32) 4 =
      some ((st.mach.data.regs.get .s0).toNat : Int) := by
    have hAg : ∀ i < 4, s23.mach.data.dmem.get? ((spBase + 12#32) + BitVec.ofNat 32 i) =
        s4.mach.data.dmem.get? ((spBase + 12#32) + BitVec.ofNat 32 i) := fun i hi => by
      have hToI : ((spBase + 12#32) + BitVec.ofNat 32 i).toNat = spBase.toNat + 12 + i := by
        rw [bv32_add_toNat_no_wrap (hSp12To ▸ Nat.lt_trans (Nat.add_lt_add_left hi _)
              (by rw [Nat.add_assoc]; exact hSpNw)), hSp12To]
      rw [d23, d22, d21, d20, d19, hPresL _ (by
        rw [hToI, hNW]; dsimp only [dst]
        rcases hDisj with hD | hD
        · exact Or.inr (Nat.le_trans hD
            (Nat.le_trans (Nat.le_add_right _ 12) (Nat.le_add_right _ i)))
        · exact Or.inl (by
            rw [Nat.add_assoc]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hi 12) _) hD)),
        hD18Eq]
    rw [cl_loadInt_of_agree hAg, hD4', cl_storeInt_loadInt_same]
  obtain ⟨s24, st24, l24, pc24, d24, r24⟩ := cl_step_lw env pc23 h24
    (by
      rw [hSp23]; exact cl_isAligned32 (by
        change (spBase + 12#32).toNat % 4 = 0; rw [hSp12To, Nat.add_mod, hSpAl]))
    (by rw [hSp23]; exact hLoadS0)
  obtain ⟨s25, st25, l25, pc25, d25, r25⟩ := cl_step_addi env pc24 h25
  have hRa25 : s25.mach.data.regs.get .ra = ra := by
    rw [r25, regFile_get_set_of_ne _ (by decide), r24, regFile_get_set_of_ne _ (by decide),
      r23, r22, r21, regFile_get_set_of_ne _ (by decide),
      r20, regFile_get_set_of_ne _ (by decide), r19, regFile_get_set_of_ne _ (by decide),
      hRegL .ra (by decide) (by decide) (by decide), r18, regFile_get_set_of_ne _ (by decide),
      r17, r16, r15, regFile_get_set_of_ne _ (by decide), r14, regFile_get_set_of_ne _ (by decide),
      r13, regFile_get_set_of_ne _ (by decide), r12, regFile_get_set_of_ne _ (by decide),
      r11, regFile_get_set_of_ne _ (by decide), r10, r9, regFile_get_set_of_ne _ (by decide),
      r8, regFile_get_set_of_ne _ (by decide), r7, regFile_get_set_of_ne _ (by decide),
      r6, r5, regFile_get_set_of_ne _ (by decide), r4, r3, regFile_get_set_of_ne _ (by decide),
      r2, r1, regFile_get_set_of_ne _ (by decide), hRa]
  obtain ⟨s26, st26, pc26, d26, r26, _, l26, _⟩ :=
    boot0Step_jalr_ex (env := env) (st := s25) pc25 h26
    (tgt := ra)
    (by
      rw [hRa25, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      cl_ra_even hRaAl])
    hRaAl
  -- Chain all `Boot0StepsAvoids` steps
  have hBPro1 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 9 st s9 :=
    cl_b_tr (cl_boot0_step_avoids hPc (by decide) st1)
     (cl_b_tr (cl_boot0_step_avoids pc1 (by decide) st2)
      (cl_b_tr (cl_boot0_step_avoids pc2 (by decide) st3)
       (cl_b_tr (cl_boot0_step_avoids pc3 (by decide) st4)
        (cl_b_tr (cl_boot0_step_avoids pc4 (by decide) st5)
         (cl_b_tr (cl_boot0_step_avoids pc5 (by decide) st6)
          (cl_b_tr (cl_boot0_step_avoids pc6 (by decide) st7)
           (cl_b_tr (cl_boot0_step_avoids pc7 (by decide) st8)
                    (cl_boot0_step_avoids pc8 (by decide) st9))))))))
  have hBPro2 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 9 s9 s18 :=
    cl_b_tr (cl_boot0_step_avoids pc9 (by decide) st10)
     (cl_b_tr (cl_boot0_step_avoids pc10 (by decide) st11)
      (cl_b_tr (cl_boot0_step_avoids pc11 (by decide) st12)
       (cl_b_tr (cl_boot0_step_avoids pc12 (by decide) st13)
        (cl_b_tr (cl_boot0_step_avoids pc13 (by decide) st14)
         (cl_b_tr (cl_boot0_step_avoids pc14 (by decide) st15)
          (cl_b_tr (cl_boot0_step_avoids pc15 (by decide) st16)
           (cl_b_tr (cl_boot0_step_avoids pc16 (by decide) st17)
                    (cl_boot0_step_avoids pc17 (by decide) st18))))))))
  have hBEpi : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 8 sL s26 :=
    cl_b_tr (cl_boot0_step_avoids pcL (by decide) st19)
     (cl_b_tr (cl_boot0_step_avoids pc19 (by decide) st20)
      (cl_b_tr (cl_boot0_step_avoids pc20 (by decide) st21)
       (cl_b_tr (cl_boot0_step_avoids pc21 (by decide) st22)
        (cl_b_tr (cl_boot0_step_avoids pc22 (by decide) st23)
         (cl_b_tr (cl_boot0_step_avoids pc23 (by decide) st24)
          (cl_b_tr (cl_boot0_step_avoids pc24 (by decide) st25)
                   (cl_boot0_step_avoids pc25 (by decide) st26)))))))
  have hDFin : s26.mach.data.dmem = sL.mach.data.dmem := by
    rw [d26, d25, d24, d23, d22, d21, d20, d19]
  refine ⟨_, s26, cl_b_tr (cl_b_tr (cl_b_tr hBPro1 hBPro2) hBL) hBEpi, ?_,
    hDFin.symm ▸ hInvL, hDFin.symm ▸ nonSramEq_trans hNs4 (hD18Eq.symm ▸ hNsL), pc26, ?_, ?_, ?_⟩
  · rw [l26, l25, l24, l23, l22, l21, l20, l19, lL, l18, l17, l16, l15,
      l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1]
  · rw [r26, regFile_set_x0, r25, regFile_get_set_same _ (by decide),
        r24, regFile_get_set_of_ne _ (by decide), hSp23]; rfl
  · intro r hr
    by_cases hs0 : r = .s0
    · subst hs0
      rw [r26, regFile_set_x0, r25, regFile_get_set_of_ne _ (by decide),
          r24, regFile_get_set_same _ (by decide)]
      apply BitVec.eq_of_toNat_eq; simp
    · have hNot : r ≠ .a5 ∧ r ≠ .t6 ∧ r ≠ .a2 ∧ r ≠ .a1 ∧ r ≠ .a3 ∧ r ≠ .a4 ∧ r ≠ .a6 ∧
          r ≠ .a7 ∧ r ≠ .t1 ∧ r ≠ .sp := by
        simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hs0
        all_goals decide
      rw [r26, regFile_set_x0, r25, regFile_get_set_of_ne _ hNot.2.2.2.2.2.2.2.2.2.symm,
          r24, regFile_get_set_of_ne _ (Ne.symm hs0),
          r23, r22, r21, regFile_get_set_of_ne _ hNot.2.2.2.2.2.1.symm,
          r20, regFile_get_set_of_ne _ hNot.2.2.1.symm, r19,
            regFile_get_set_of_ne _ hNot.2.2.2.1.symm,
          hRegL r hNot.1 hNot.2.1 hNot.2.2.1, r18, regFile_get_set_of_ne _ hNot.2.2.1.symm,
          r17, r16, r15, regFile_get_set_of_ne _ hNot.2.2.2.2.1.symm,
          r14, regFile_get_set_of_ne _ hNot.2.2.1.symm, r13,
            regFile_get_set_of_ne _ hNot.2.2.2.2.2.1.symm,
          r12, regFile_get_set_of_ne _ hNot.2.2.2.2.2.2.2.1.symm, r11,
            regFile_get_set_of_ne _ (Ne.symm hs0),
          r10, r9, regFile_get_set_of_ne _ hNot.2.1.symm, r8,
            regFile_get_set_of_ne _ hNot.2.2.2.2.2.2.1.symm,
          r7, regFile_get_set_of_ne _ hNot.2.2.2.2.1.symm, r6, r5,
            regFile_get_set_of_ne _ hNot.2.2.2.2.1.symm,
          r4, r3, regFile_get_set_of_ne _ hNot.2.2.2.2.2.2.2.2.2.symm, r2, r1,
          regFile_get_set_of_ne _ hNot.2.2.2.2.2.2.2.2.1.symm]
  · intro a hOutSp hOutDst
    rw [hDFin, hPresL a (hNW.symm ▸ hOutDst), hD18Eq, hD4']
    exact cl_storeInt_get?_out (Nat.lt_of_le_of_lt hSlotSpan.2 cl_sram_top_lt)
      (hSp12To ▸ cl_out_of_sub hOutSp (Nat.le_add_right _ 12)
        (by rw [Nat.add_assoc]; exact Nat.le_refl _))

public theorem av_memset_aligned_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avMemsetAlSummary := by
  intro st spBase ra dstOpt hInv hPc hSp _ _ _ hRa hRaAl hArgs
  simp only [avMemsetAlSummary, Bool.false_eq_true, ↓reduceIte] at hArgs hPc hSp ⊢
  rcases hArgs with ⟨len, hLen4, hLenMod4, hA2Eq, hDstOpt, hDstAl, hDstSram, _⟩
  subst hDstOpt
  let dst := st.mach.data.regs.get .a0
  have hDstNw : dst.toNat + len < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 cl_sram_top_lt
  have hLenLt : len < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left len _) hDstNw
  have hLenNat : (BitVec.ofNat 32 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt]
  have h01 : boot0FetchDecode 0x6001_3dfc#32 = some (2, ⟨.ADDI .a3 .x0 (.int64 16)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have h02 : boot0FetchDecode 0x6001_3dfe#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 94)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hRet : boot0FetchDecode 0x6001_3e5a#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s1, st1, l1, pc1, d1, r1⟩ := cl_step_addi env hPc h01
  have hUlt1 : (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = decide (len < 16) := by
    rw [r1, regFile_get_set_of_ne _ (by decide), regFile_get_set_same _ (by decide),
        hA2Eq, regFile_get_x0, BitVec.zero_add, BitVec.ult, hLenNat]; rfl
  by_cases hSmall : len < 16
  · have hS1 : boot0FetchDecode 0x6001_3e5c#32 = some (2, ⟨.ADD .a3 .x0 .a0⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hS2 : boot0FetchDecode 0x6001_3e5e#32 = some (4, ⟨.ADD .a4 .a0 .a2⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hS3 : boot0FetchDecode 0x6001_3e62#32 = some (4, ⟨.BLTU .a0 .a4 (.int64 (-18))⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    obtain ⟨s2, st2, l2, pc2, d2, r2⟩ := cl_step_br env pc1 h02 (cond := true) (by decide)
      (Or.inr (Or.inr (Or.inl ⟨.a2, .a3, rfl, by rw [hUlt1, decide_eq_true hSmall]⟩)))
    obtain ⟨s3, st3, l3, pc3, d3, r3⟩ := cl_step_add env pc2 hS1
    obtain ⟨s4, st4, l4, pc4, d4, r4⟩ := cl_step_add env pc3 hS2
    have hUlt4 : (s4.mach.data.regs.get .a0).ult (s4.mach.data.regs.get .a4) = true := by
      rw [r4, regFile_get_set_of_ne _ (by decide), regFile_get_set_same _ (by decide),
          r3, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
          r2, r1, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
          hA2Eq, BitVec.ult, bv32_add_toNat_no_wrap hDstNw, decide_eq_true_eq]
      have hLenPos : 0 < len := Nat.lt_of_lt_of_le (by decide) hLen4
      exact Nat.lt_add_of_pos_right hLenPos
    obtain ⟨s5, st5, l5, pc5, d5, r5⟩ := cl_step_br env pc4 hS3 (cond := true) (by decide)
      (Or.inr (Or.inr (Or.inl ⟨.a0, .a4, rfl, hUlt4⟩)))
    have hD5 : s5.mach.data.dmem = st.mach.data.dmem := by rw [d5, d4, d3, d2, d1]
    obtain ⟨sL, hBL, lL, hInvL, hNsL, pcL, hRegL, hPresL⟩ :=
      cl_memset_byte_loop env dst len hDstSram len s5
        (Nat.lt_of_lt_of_le (by decide) hLen4) (Nat.le_refl _)
        (hD5.symm ▸ hInv) pc5
        (by rw [r5, r4, regFile_get_set_of_ne _ (by decide), r3, regFile_get_set_same _ (by decide),
                regFile_get_x0, BitVec.zero_add, r2, r1, regFile_get_set_of_ne _ (by decide),
                Nat.sub_self]; exact (BitVec.add_zero _).symm)
        (by
          rw [r5, r4, regFile_get_set_of_ne _ (by decide), r3,
          regFile_get_set_of_ne _ (by decide),
                r2, r1, regFile_get_set_of_ne _ (by decide), hA2Eq])
    have hRaL : sL.mach.data.regs.get .ra = ra := by
      rw [hRegL .ra (by decide) (by decide), r5, r4, regFile_get_set_of_ne _ (by decide),
          r3, regFile_get_set_of_ne _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide), hRa]
    obtain ⟨sF, stF, pcF, dF, rF, _, lF, _⟩ := boot0Step_jalr_ex (env := env) (st := sL) pcL hRet
      (tgt := ra)
      (by
        rw [hRaL, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        cl_ra_even hRaAl])
      hRaAl
    have hBPre : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 5 st s5 :=
      cl_b_tr (cl_boot0_step_avoids hPc (by decide) st1)
       (cl_b_tr (cl_boot0_step_avoids pc1 (by decide) st2)
        (cl_b_tr (cl_boot0_step_avoids pc2 (by decide) st3)
         (cl_b_tr (cl_boot0_step_avoids pc3 (by decide) st4)
                  (cl_boot0_step_avoids pc4 (by decide) st5))))
    refine ⟨_, sF, cl_b_tr (cl_b_tr hBPre hBL) (cl_boot0_step_avoids pcL (by decide) stF),
      by rw [lF, lL, l5, l4, l3, l2,
        l1], dF.symm ▸ hInvL, dF.symm ▸ hD5.symm ▸ hNsL, pcF, ?_, ?_, ?_⟩
    · rw [rF, regFile_set_x0, hRegL .sp (by decide) (by decide), r5, r4,
          regFile_get_set_of_ne _ (by decide), r3, regFile_get_set_of_ne _ (by decide),
          r2, r1, regFile_get_set_of_ne _ (by decide), hSp]
    · intro r hr
      have hNot : r ≠ .a2 ∧ r ≠ .a3 ∧ r ≠ .a4 := by
        simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      rw [rF, regFile_set_x0, hRegL r hNot.1 hNot.2.1, r5, r4,
        regFile_get_set_of_ne _ hNot.2.2.symm,
          r3, regFile_get_set_of_ne _ hNot.2.1.symm, r2, r1, regFile_get_set_of_ne _ hNot.2.1.symm]
    · intro a _ hOutDst; rw [dF, hPresL a hOutDst, hD5]
  · -- `16 ≤ len`: word memset path
    have h03 : boot0FetchDecode 0x6001_3e02#32 = some (4, ⟨.SUB .a3 .x0 .a0⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h04 : boot0FetchDecode 0x6001_3e06#32 = some (4, ⟨.ANDI .a6 .a3 (.int64 3)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h05 : boot0FetchDecode 0x6001_3e0a#32 = some (4, ⟨.ADD .a4 .a0 .a6⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h06 : boot0FetchDecode 0x6001_3e0e#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 18)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h07 : boot0FetchDecode 0x6001_3e20#32 = some (4, ⟨.SUB .a2 .a2 .a6⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h08 : boot0FetchDecode 0x6001_3e24#32 = some (4, ⟨.ANDI .a3 .a2 (.int64 (-4))⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h09 : boot0FetchDecode 0x6001_3e28#32 = some (2, ⟨.ADD .a3 .a3 .a4⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h10 : boot0FetchDecode 0x6001_3e2a#32 = some (4, ⟨.BGEU .a4 .a3 (.int64 28)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h11 : boot0FetchDecode 0x6001_3e2e#32 = some (4, ⟨.ANDI .a6 .a1 (.int64 255)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h12 : boot0FetchDecode 0x6001_3e32#32 = some (4, ⟨.LUI .a5 (.int64 4112)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h13 : boot0FetchDecode 0x6001_3e36#32 = some (4, ⟨.ADDI .a5 .a5 (.int64 257)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h14 : boot0FetchDecode 0x6001_3e3a#32 = some (4, ⟨.MUL .a5 .a6 .a5⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h15 : boot0FetchDecode 0x6001_3e46#32 = some (2, ⟨.ANDI .a2 .a2 (.int64 3)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h16 : boot0FetchDecode 0x6001_3e48#32 = some (4, ⟨.ADD .a4 .a3 .a2⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have h17 : boot0FetchDecode 0x6001_3e4c#32 = some (4, ⟨.BGEU .a3 .a4 (.int64 14)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    obtain ⟨s2, st2, l2, pc2, d2, r2⟩ := cl_step_br env pc1 h02 (cond := false) (by decide)
      (Or.inr (Or.inr (Or.inl ⟨.a2, .a3, rfl, by rw [hUlt1, decide_eq_false hSmall]⟩)))
    obtain ⟨s3, st3, l3, pc3, d3, r3⟩ := cl_step_sub env pc2 h03
    obtain ⟨s4, st4, l4, pc4, d4, r4⟩ := cl_step_andi env pc3 h04
    have hA6_4 : s4.mach.data.regs.get .a6 = 0#32 := by
      rw [r4, regFile_get_set_same _ (by decide), r3, regFile_get_set_same _ (by decide),
          regFile_get_x0, r2, r1, regFile_get_set_of_ne _ (by decide)]
      exact cl_and3_zero (cl_neg_mod4 hDstAl)
    obtain ⟨s5, st5, l5, pc5, d5, r5⟩ := cl_step_add env pc4 h05
    have hA0_5 : s5.mach.data.regs.get .a0 = dst := by
      rw [r5, regFile_get_set_of_ne _ (by decide), r4, regFile_get_set_of_ne _ (by decide),
          r3, regFile_get_set_of_ne _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide)]
    have hA4_5 : s5.mach.data.regs.get .a4 = dst := by
      rw [r5, regFile_get_set_same _ (by decide), hA6_4, BitVec.add_zero,
          r4, regFile_get_set_of_ne _ (by decide), r3, regFile_get_set_of_ne _ (by decide),
          r2, r1, regFile_get_set_of_ne _ (by decide)]
    obtain ⟨s6, st6, l6, pc6, d6, r6⟩ := cl_step_br env pc5 h06 (cond := true) (by decide)
      (Or.inr (Or.inr (Or.inr ⟨.a0, .a4, rfl, by rw [hA0_5, hA4_5, BitVec.ult]; simp⟩)))
    obtain ⟨s7, st7, l7, pc7, d7, r7⟩ := cl_step_sub env pc6 h07
    have hA2_7 : s7.mach.data.regs.get .a2 = BitVec.ofNat 32 len := by
      rw [r7, regFile_get_set_same _ (by decide), r6, r5, regFile_get_set_of_ne _ (by decide),
          regFile_get_set_of_ne _ (by decide), hA6_4, BitVec.sub_zero,
          r4, regFile_get_set_of_ne _ (by decide), r3, regFile_get_set_of_ne _ (by decide),
          r2, r1, regFile_get_set_of_ne _ (by decide), hA2Eq]
    obtain ⟨s8, st8, l8, pc8, d8, r8⟩ := cl_step_andi env pc7 h08
    have hA3_8 : s8.mach.data.regs.get .a3 = BitVec.ofNat 32 len := by
      rw [r8, regFile_get_set_same _ (by decide), hA2_7]
      exact cl_and_neg4 (by rw [hLenNat]; exact hLenMod4)
    obtain ⟨s9, st9, l9, pc9, d9, r9⟩ := cl_step_add env pc8 h09
    have hA4_9 : s9.mach.data.regs.get .a4 = dst := by
      rw [r9, regFile_get_set_of_ne _ (by decide), r8, regFile_get_set_of_ne _ (by decide),
          r7, regFile_get_set_of_ne _ (by decide), r6, hA4_5]
    have hA3_9 : s9.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 len := by
      rw [r9, regFile_get_set_same _ (by decide), hA3_8,
          r8, regFile_get_set_of_ne _ (by decide), r7, regFile_get_set_of_ne _ (by decide),
          r6, hA4_5, BitVec.add_comm]
    have hGe9 : (!(s9.mach.data.regs.get .a4).ult (s9.mach.data.regs.get .a3)) = false := by
      rw [hA4_9, hA3_9, BitVec.ult, bv32_add_toNat_no_wrap hDstNw]
      simp only [Bool.not_eq_false', decide_eq_true_eq]
      exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) hLen4)
    obtain ⟨s10, st10, l10, pc10, d10, r10⟩ := cl_step_br env pc9 h10 (cond := false) (by decide)
      (Or.inr (Or.inr (Or.inr ⟨.a4, .a3, rfl, hGe9⟩)))
    obtain ⟨s11, st11, l11, pc11, d11, r11⟩ := cl_step_andi env pc10 h11
    obtain ⟨s12, st12, l12, pc12, d12, r12⟩ := cl_step_lui env pc11 h12
    obtain ⟨s13, st13, l13, pc13, d13, r13⟩ := cl_step_addi env pc12 h13
    obtain ⟨s14, st14, l14, pc14, d14, r14⟩ := cl_step_mul env pc13 h14
    let nW := len / 4
    have hNW : 4 * nW = len := by
      have h := Nat.div_add_mod len 4; rw [hLenMod4, Nat.add_zero] at h; exact h
    have hNwPos : 0 < nW := Nat.div_pos hLen4 (by decide)
    have hD14 : s14.mach.data.dmem = st.mach.data.dmem := by
      rw [d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]
    obtain ⟨sL, hBL, lL, hInvL, hNsL, pcL, hRegL, hPresL⟩ :=
      cl_memset_word_loop env dst nW hDstAl (hNW.symm ▸ hDstSram) nW s14 hNwPos (Nat.le_refl _)
        (hD14.symm ▸ hInv) pc14
        (by rw [r14, regFile_get_set_of_ne _ (by decide), r13, regFile_get_set_of_ne _ (by decide),
                r12, regFile_get_set_of_ne _ (by decide), r11, regFile_get_set_of_ne _ (by decide),
                r10, hA4_9]; simp)
        (by rw [r14, regFile_get_set_of_ne _ (by decide), r13, regFile_get_set_of_ne _ (by decide),
                r12, regFile_get_set_of_ne _ (by decide), r11, regFile_get_set_of_ne _ (by decide),
                r10, hA3_9, hNW])
    obtain ⟨s15, st15, l15, pc15, d15, r15⟩ := cl_step_andi env pcL h15
    have hA2_15 : s15.mach.data.regs.get .a2 = 0#32 := by
      rw [r15, regFile_get_set_same _ (by decide), hRegL .a2 (by decide),
          r14, regFile_get_set_of_ne _ (by decide), r13, regFile_get_set_of_ne _ (by decide),
          r12, regFile_get_set_of_ne _ (by decide), r11, regFile_get_set_of_ne _ (by decide),
          r10, r9, regFile_get_set_of_ne _ (by decide), r8, regFile_get_set_of_ne _ (by decide),
          hA2_7]
      exact cl_and3_zero (by rw [hLenNat]; exact hLenMod4)
    obtain ⟨s16, st16, l16, pc16, d16, r16⟩ := cl_step_add env pc15 h16
    have hA4_16 : s16.mach.data.regs.get .a4 = s16.mach.data.regs.get .a3 := by
      rw [r16, regFile_get_set_same _ (by decide), regFile_get_set_of_ne _ (by decide),
          hA2_15, BitVec.add_zero]
    obtain ⟨s17, st17, l17, pc17, d17, r17⟩ := cl_step_br env pc16 h17 (cond := true) (by decide)
      (Or.inr (Or.inr (Or.inr ⟨.a3, .a4, rfl, by rw [hA4_16, BitVec.ult]; simp⟩)))
    have hRa17 : s17.mach.data.regs.get .ra = ra := by
      rw [r17, r16, regFile_get_set_of_ne _ (by decide), r15, regFile_get_set_of_ne _ (by decide),
          hRegL .ra (by decide), r14, regFile_get_set_of_ne _ (by decide),
          r13, regFile_get_set_of_ne _ (by decide), r12, regFile_get_set_of_ne _ (by decide),
          r11, regFile_get_set_of_ne _ (by decide), r10, r9, regFile_get_set_of_ne _ (by decide),
          r8, regFile_get_set_of_ne _ (by decide), r7, regFile_get_set_of_ne _ (by decide),
          r6, r5, regFile_get_set_of_ne _ (by decide), r4, regFile_get_set_of_ne _ (by decide),
          r3, regFile_get_set_of_ne _ (by decide), r2, r1, regFile_get_set_of_ne _ (by decide), hRa]
    obtain ⟨sF, stF, pcF, dF, rF, _, lF, _⟩ := boot0Step_jalr_ex (env := env) (st := s17) pc17 hRet
      (tgt := ra)
      (by
        rw [hRa17, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        cl_ra_even hRaAl])
      hRaAl
    have hB1 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 7 st s7 :=
      cl_b_tr (cl_boot0_step_avoids hPc (by decide) st1)
       (cl_b_tr (cl_boot0_step_avoids pc1 (by decide) st2)
        (cl_b_tr (cl_boot0_step_avoids pc2 (by decide) st3)
         (cl_b_tr (cl_boot0_step_avoids pc3 (by decide) st4)
          (cl_b_tr (cl_boot0_step_avoids pc4 (by decide) st5)
           (cl_b_tr (cl_boot0_step_avoids pc5 (by decide) st6)
                    (cl_boot0_step_avoids pc6 (by decide) st7))))))
    have hB2 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 7 s7 s14 :=
      cl_b_tr (cl_boot0_step_avoids pc7 (by decide) st8)
       (cl_b_tr (cl_boot0_step_avoids pc8 (by decide) st9)
        (cl_b_tr (cl_boot0_step_avoids pc9 (by decide) st10)
         (cl_b_tr (cl_boot0_step_avoids pc10 (by decide) st11)
          (cl_b_tr (cl_boot0_step_avoids pc11 (by decide) st12)
           (cl_b_tr (cl_boot0_step_avoids pc12 (by decide) st13)
                    (cl_boot0_step_avoids pc13 (by decide) st14))))))
    have hB3 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 4 sL sF :=
      cl_b_tr (cl_boot0_step_avoids pcL (by decide) st15)
       (cl_b_tr (cl_boot0_step_avoids pc15 (by decide) st16)
        (cl_b_tr (cl_boot0_step_avoids pc16 (by decide) st17)
                 (cl_boot0_step_avoids pc17 (by decide) stF)))
    have hDF : sF.mach.data.dmem = sL.mach.data.dmem := by rw [dF, d17, d16, d15]
    refine ⟨_, sF, cl_b_tr (cl_b_tr (cl_b_tr hB1 hB2) hBL) hB3,
      by rw [lF, l17, l16, l15, lL, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1],
      hDF.symm ▸ hInvL, hDF.symm ▸ hD14.symm ▸ hNsL, pcF, ?_, ?_, ?_⟩
    · rw [rF, regFile_set_x0, r17, r16, regFile_get_set_of_ne _ (by decide),
          r15, regFile_get_set_of_ne _ (by decide), hRegL .sp (by decide),
          r14, regFile_get_set_of_ne _ (by decide), r13, regFile_get_set_of_ne _ (by decide),
          r12, regFile_get_set_of_ne _ (by decide), r11, regFile_get_set_of_ne _ (by decide),
          r10, r9, regFile_get_set_of_ne _ (by decide), r8, regFile_get_set_of_ne _ (by decide),
          r7, regFile_get_set_of_ne _ (by decide), r6, r5, regFile_get_set_of_ne _ (by decide),
          r4, regFile_get_set_of_ne _ (by decide), r3, regFile_get_set_of_ne _ (by decide),
          r2, r1, regFile_get_set_of_ne _ (by decide), hSp]
    · intro r hr
      have hNot : r ≠ .a2 ∧ r ≠ .a3 ∧ r ≠ .a4 ∧ r ≠ .a5 ∧ r ≠ .a6 := by
        simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      rw [rF, regFile_set_x0, r17, r16, regFile_get_set_of_ne _ hNot.2.2.1.symm,
          r15, regFile_get_set_of_ne _ hNot.1.symm, hRegL r hNot.2.2.1,
          r14, regFile_get_set_of_ne _ hNot.2.2.2.1.symm, r13,
            regFile_get_set_of_ne _ hNot.2.2.2.1.symm,
          r12, regFile_get_set_of_ne _ hNot.2.2.2.1.symm, r11,
            regFile_get_set_of_ne _ hNot.2.2.2.2.symm,
          r10, r9, regFile_get_set_of_ne _ hNot.2.1.symm, r8, regFile_get_set_of_ne _ hNot.2.1.symm,
          r7, regFile_get_set_of_ne _ hNot.1.symm, r6, r5, regFile_get_set_of_ne _ hNot.2.2.1.symm,
          r4, regFile_get_set_of_ne _ hNot.2.2.2.2.symm, r3, regFile_get_set_of_ne _ hNot.2.1.symm,
          r2, r1, regFile_get_set_of_ne _ hNot.2.1.symm]
    · intro a _ hOutDst; rw [hDF, hPresL a (hNW.symm ▸ hOutDst), hD14]

public theorem av_fe_square_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFeSquareSummary :=
  av_prove_summary env (summs := []) avFeSquareSummary 579 rfl rfl (by decide) (by decide)
    (fun _ h => by cases h) (by decide +kernel)

public theorem av_fe_mul_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFeMulSummary :=
  av_prove_summary env (summs := []) avFeMulSummary 1255 rfl rfl (by decide) (by decide)
    (fun _ h => by cases h) (by decide +kernel)

public theorem av_fe_sub_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFeSubSummary :=
  av_prove_summary env (summs := [avMemcpyAlSummary]) avFeSubSummary 263 rfl rfl (by decide)
    (by decide)
    (fun s h => by simp only [List.mem_cons, List.not_mem_nil,
      or_false] at h; subst h; exact av_memcpy_aligned_sound env)
    (by decide +kernel)

public theorem av_fe_neg_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFeNegSummary :=
  av_prove_summary env (summs := [avMemcpyAlSummary]) avFeNegSummary 241 rfl rfl (by decide)
    (by decide)
    (fun s h => by simp only [List.mem_cons, List.not_mem_nil,
      or_false] at h; subst h; exact av_memcpy_aligned_sound env)
    (by decide +kernel)

public theorem av_fe_cond_assign_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFeCondAssignSummary :=
  av_prove_summary env (summs := []) avFeCondAssignSummary 86 rfl rfl (by decide) (by decide)
    (fun _ h => by cases h) (by decide +kernel)

public theorem av_fe_to_bytes_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFeToBytesSummary :=
  av_prove_summary env (summs := []) avFeToBytesSummary 358 rfl rfl (by decide) (by decide)
    (fun _ h => by cases h) (by decide +kernel)

public theorem av_fe_ct_eq_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFeCtEqSummary :=
  av_prove_summary env (summs := [avBlackBoxSummary, avFeToBytesSummary]) avFeCtEqSummary 543
    rfl rfl (by decide) (by decide)
    (fun s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact av_black_box_sound env
      · exact av_fe_to_bytes_sound env)
    (by decide +kernel)

private def pow2kBodyCfg : AvCfg :=
  { stkBytes := 404
  , argSize := fun t => if t == 0 then 40 else if t == 1 then 40 else 0
  , argWritable := fun t => t == 0
  , argAlign4 := fun t => t == 0 || t == 1 }

private def pow2kBodyInit : AvState :=
  ⟨0x6001_059c#32, false,
    ((avRegsInit 272 .unk .unk .unk).set .ra .unk).set .s0 (.argPtr 0 0), .leaf .unk⟩

private def pow2kCheckBody (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_05b4#32) && (s.regs.get .sp == .spOff 272) &&
  (s.regs.get .s0 == .argPtr 0 0) && (s.regs.get .s1 == .symCal .s1) &&
  (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
  (s.regs.get .s4 == .symCal .s4) && (s.regs.get .s5 == .symCal .s5) &&
  (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s7 == .symCal .s7) &&
  (s.regs.get .s8 == .symCal .s8) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11)

private def pow2kCheckPro (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_059c#32) && (s.regs.get .sp == .spOff 272) &&
  (s.regs.get .s0 == .argPtr 0 0) &&
  (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
  (s.regs.get .s4 == .symCal .s4) && (s.regs.get .s5 == .symCal .s5) &&
  (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s7 == .symCal .s7) &&
  (s.regs.get .s8 == .symCal .s8) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11) &&
  (s.stk.get 6 101 == .symCal .s1) && (s.stk.get 6 102 == .symCal .s0) &&
  (s.stk.get 6 103 == .symRa)

private def pow2kEpiInit : AvState :=
  ⟨0x6001_05b8#32, false,
   (((avRegsInit 272 .unk .unk .unk).set .ra .unk).set .s0 (.argPtr 0 0)).set .s1 .unk,
   ((((Tree4.leaf AvVal.unk).set 6 101 (.symCal .s1)).set 6 102 (.symCal .s0)).set 6 103 .symRa)⟩

private theorem pow2k_pro_dec :
    (avRun (avCfgOfSummary avFePow2kSummary) [avFeSquareSummary] isCryptoPcB 193
      (avInitOfSummary avFePow2kSummary)).map pow2kCheckPro = some true := by decide +kernel

private theorem pow2k_body_dec :
    (avRun pow2kBodyCfg [avFeSquareSummary] isCryptoPcB 187 pow2kBodyInit).map
      pow2kCheckBody = some true := by decide +kernel

private theorem pow2k_epi_dec :
    (avRun (avCfgOfSummary avFePow2kSummary) [avMemcpyAlSummary] isCryptoPcB 11
      pow2kEpiInit).map (avCheckReturn 416) = some true := by decide +kernel

public theorem av_fe_pow2k_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFePow2kSummary := by
  intro st spBase ra dstOpt hInv hPc hSp hSpAl _ hSpSram hRa hRaAl hArgs
  simp only [avFePow2kSummary, Bool.false_eq_true, ↓reduceIte] at hArgs hPc hSp hSpSram ⊢
  rcases hArgs with ⟨⟨hA0Al, hA0Sram, hA0Disj⟩, ⟨hA1Al, hA1Ok⟩, _, hDstEq⟩
  subst hDstEq
  let e : AvEnv :=
    { spBase := spBase, stkBytes := 416, ra := ra, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then st.mach.data.regs.get .a0
        else if t == 1 then st.mach.data.regs.get .a1 else st.mach.data.regs.get .a2
    , argSize := (avCfgOfSummary avFePow2kSummary).argSize
    , argWritable := (avCfgOfSummary avFePow2kSummary).argWritable
    , argAlign4 := (avCfgOfSummary avFePow2kSummary).argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨hSpAl, (by change 416 % 4 = 0; decide), (by change 416 ≤ 16384; decide),
      hSpSram, hRaAl, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ => exact ⟨fun _ => hA0Al, hA0Sram, hA0Disj⟩
    | 1, _ => exact ⟨fun _ => hA1Al, hA1Ok⟩
    | 2, _ | 3, _ => simp [e, avCfgOfSummary, avFePow2kSummary] at hPos
  have hInitM : AvStateMatches e (avInitOfSummary avFePow2kSummary) st := by
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 => exact ⟨Nat.le_refl _, hSp⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | x10 => exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
    | x11 => exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
    | _ => trivial
  have hSqS : ∀ s ∈ [avFeSquareSummary], AvSummarySound env x (fun p => isCryptoPcB p = true) s :=
    by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
    exact av_fe_square_sound env
  -- Step 1: Prologue (`0x6001_0578 → 0x6001_059c`, 193 steps)
  have hProDec := pow2k_pro_dec
  cases hProRes : avRun (avCfgOfSummary avFePow2kSummary) [avFeSquareSummary] isCryptoPcB 193
      (avInitOfSummary avFePow2kSummary) with
  | none => rw [hProRes] at hProDec; cases hProDec
  | some sPro =>
    rw [hProRes] at hProDec; simp only [Option.map_some, Option.some.injEq] at hProDec
    obtain ⟨nPro, stPro, hBPro, hLPro, hInvPro, hNsPro, hPresPro, hMPro⟩ :=
      avRun_sound env hE hSqS 193 hInv hInitM hProRes
    unfold pow2kCheckPro at hProDec
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hProDec
    rcases hProDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPDone, hPPc⟩, hPSp⟩, hPS0⟩, hPS2⟩, hPS3⟩, hPS4⟩, hPS5⟩,
      hPS6⟩, hPS7⟩, hPS8⟩, hPS9⟩, hPS10⟩, hPS11⟩, hP101⟩, hP102⟩, hP103⟩
    -- Step 2: Loop (`0x6001_059c → 0x6001_05b8`) by induction on remaining count `k`
    have hBodyDec := pow2k_body_dec
    have hdDec : boot0FetchDecode 0x6001_05b4#32 = some (2, ⟨.ADDI .s1 .s1 (.int64 (-1))⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hdBr : boot0FetchDecode 0x6001_05b6#32 = some (2, ⟨.BNE .s1 .x0 (.int64 (-26))⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hLoop : ∀ (k : Nat) (stL : MmioState 32),
        0 < k →
          (if stL.mach.data.regs.get .s1 =
          0#32 then 2 ^ 32 else (stL.mach.data.regs.get .s1).toNat) = k →
        FiveCoreRealMemInv x stL.mach.data.dmem →
        stL.mach.pc = pc64 0x6001_059c#32 →
        stL.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 272 →
        stL.mach.data.regs.get .s0 = st.mach.data.regs.get .a0 →
        ∃ (nL : Nat) (stE : MmioState 32),
          Boot0StepsAvoids env (fun p => isCryptoPcB p = true) nL stL stE ∧
          stE.mmioLog = stL.mmioLog ∧ FiveCoreRealMemInv x stE.mach.data.dmem ∧
          NonSramEq stL.mach.data.dmem stE.mach.data.dmem ∧
          stE.mach.pc = pc64 0x6001_05b8#32 ∧
          stE.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 272 ∧
          stE.mach.data.regs.get .s0 = st.mach.data.regs.get .a0 ∧
          (∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
            stE.mach.data.regs.get r = stL.mach.data.regs.get r) ∧
          (∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 404 ≤ a.toNat) →
            (a.toNat < (st.mach.data.regs.get .a0).toNat ∨
              (st.mach.data.regs.get .a0).toNat + 40 ≤ a.toNat) →
            stE.mach.data.dmem.get? a = stL.mach.data.dmem.get? a) := by
      intro k; induction k with
      | zero => intro _ hPos; exact absurd hPos (Nat.lt_irrefl 0)
      | succ m ih =>
        intro stL _ hCnt hInvL hPcL hSpL hS0L
        let eB : AvEnv :=
          { spBase := spBase, stkBytes := 404, ra := ra, rf0 := stL.mach.data.regs
          , argBase := e.argBase, argSize := pow2kBodyCfg.argSize
          , argWritable := pow2kBodyCfg.argWritable, argAlign4 := pow2kBodyCfg.argAlign4 }
        have hEB : AvEnvValid eB := by
          refine ⟨hSpAl, (by change 404 % 4 = 0; decide), (by change 404 ≤ 16384; decide),
            ⟨hSpSram.1, Nat.le_trans
              (Nat.add_le_add_left (by change 404 ≤ 416; decide) spBase.toNat) hSpSram.2⟩,
            hRaAl, fun tag hTag hPos => ?_⟩
          match tag, hTag with
          | 0, _ =>
            refine ⟨fun _ => hA0Al, hA0Sram, ?_⟩
            change SpansDisj (st.mach.data.regs.get .a0) 40 spBase 404
            rcases hA0Disj with h | h
            · exact Or.inl h
            · exact Or.inr (Nat.le_trans
                (Nat.add_le_add_left (by change 404 ≤ 416; decide) spBase.toNat) h)
          | 1, _ => exact ⟨fun _ => hA1Al, hA1Ok⟩
          | 2, _ | 3, _ => simp [eB, pow2kBodyCfg] at hPos
        have hInitB : AvStateMatches eB pow2kBodyInit stL := by
          have hGetB : ∀ r : Reg, pow2kBodyInit.regs.get r =
              match r with
              | .x0 => .lit 0#32 | .x2 => .spOff 272 | .x8 => .argPtr 0 0
              | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
              | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6
              | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
              | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by
            intro r; cases r <;> rfl
          refine ⟨hPcL, fun r => ?_, fun _ _ h => absurd rfl h⟩
          rw [hGetB r]; cases r with
          | x0 => exact regFile_get_x0 _
          | x2 => exact ⟨by change 272 ≤ 404; decide, hSpL⟩
          | x8 =>
            refine ⟨by decide, Nat.zero_le _, ?_⟩
            dsimp only [eB, e]; simp only [beq_self_eq_true, ↓reduceIte]
            rw [hS0L, BitVec.add_zero]
          | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
          | _ => trivial
        cases hBRes : avRun pow2kBodyCfg [avFeSquareSummary] isCryptoPcB 187 pow2kBodyInit with
        | none => rw [hBRes] at hBodyDec; cases hBodyDec
        | some sB =>
          rw [hBRes] at hBodyDec; simp only [Option.map_some, Option.some.injEq] at hBodyDec
          obtain ⟨nB, stB, hBB, hLB, hInvB, hNsB, hPresB, hMB⟩ :=
            avRun_sound env hEB hSqS 187 hInvL hInitB hBRes
          unfold pow2kCheckBody at hBodyDec
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hBodyDec
          rcases hBodyDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBDone, hBPc⟩, hBSp⟩, hBS0⟩, hBS1⟩, hBS2⟩, hBS3⟩,
            hBS4⟩, hBS5⟩, hBS6⟩, hBS7⟩, hBS8⟩, hBS9⟩, hBS10⟩, hBS11⟩
          have hPcB : stB.mach.pc = pc64 0x6001_05b4#32 := by
            have h := hMB.1; rw [hBDone, hBPc] at h; exact h
          have hSpB : stB.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 272 := by
            have h := hMB.2.1 .sp; rw [hBSp] at h; exact h.2
          have hS0B : stB.mach.data.regs.get .s0 = st.mach.data.regs.get .a0 := by
            have h := hMB.2.1 .s0; rw [hBS0] at h; simpa [eB, e] using h.2.2
          have hS1B : stB.mach.data.regs.get .s1 = stL.mach.data.regs.get .s1 := by
            have h := hMB.2.1 .s1; rw [hBS1] at h; exact h
          obtain ⟨stD, hStD, hLD, hPcD, hDD, hRD⟩ := cl_step_addi env hPcB hdDec
          have hS1D : stD.mach.data.regs.get .s1 = stL.mach.data.regs.get .s1 + 0xFFFF_FFFF#32 := by
            rw [hRD, regFile_get_set_same _ (by decide), hS1B]; rfl
          have hNeD : (stD.mach.data.regs.get .s1 != stD.mach.data.regs.get .x0) = decide (0 < m) :=
            by
            rw [hS1D, regFile_get_x0]
            have hS1Lt := (stL.mach.data.regs.get .s1).isLt
            cases m with
            | zero =>
              have hEq1 : stL.mach.data.regs.get .s1 = 1#32 := by
                by_cases hz : stL.mach.data.regs.get .s1 = 0#32
                · rw [ite_eq_left hz] at hCnt; exact absurd hCnt (by decide)
                · rw [ite_eq_right hz] at hCnt; apply BitVec.eq_of_toNat_eq; exact hCnt
              rw [hEq1]; rfl
            | succ m' =>
              rw [decide_eq_true (Nat.succ_pos m'), bne_iff_ne]
              intro hEq; have hN := congrArg BitVec.toNat hEq
              rw [BitVec.toNat_add] at hN; change (_ + 0xFFFF_FFFF) % 2 ^ 32 = 0 at hN
              by_cases hz : stL.mach.data.regs.get .s1 = 0#32
              · rw [hz] at hN; simp at hN
              · rw [ite_eq_right hz] at hCnt
                have hM1Lt : m' + 1 < 2 ^ 32 :=
                  Nat.lt_trans (Nat.lt_succ_self _)
                    (by change m' + 1 + 1 < 2 ^ 32; rw [← hCnt]; exact hS1Lt)
                have hEqSum : m' + 1 + 1 + 0xFFFF_FFFF = (m' + 1) + 2 ^ 32 :=
                  (Nat.add_assoc (m' + 1) 1 0xFFFF_FFFF).trans
                    (congrArg ((m' + 1) + ·) (by decide : 1 + 0xFFFF_FFFF = 2 ^ 32))
                rw [hCnt, hEqSum, Nat.add_mod_right, Nat.mod_eq_of_lt hM1Lt] at hN
                exact Nat.succ_ne_zero m' hN
          obtain ⟨stBr, hStBr, hLBr, hPcBr, hDBr, hRBr⟩ := cl_step_br env hPcD hdBr
            (cond := decide (0 < m))
            (by
              cases m with
              | zero => decide
              | succ _ => simp only [decide_eq_true (Nat.succ_pos _), ↓reduceIte]; decide)
            (Or.inr (Or.inl ⟨.s1, .x0, rfl, hNeD⟩))
          have hB1 := cl_b_tr hBB (cl_b_tr (cl_boot0_step_avoids hPcB (by decide) hStD)
            (cl_boot0_step_avoids hPcD (by decide) hStBr))
          have hReg1 : ∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
              stBr.mach.data.regs.get r = stL.mach.data.regs.get r := fun r hr => by
            rw [hRBr, hRD, regFile_get_set_of_ne _ (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first
              | (have h := hMB.2.1 .s2; rw [hBS2] at h; exact h)
              | (have h := hMB.2.1 .s3; rw [hBS3] at h; exact h)
              | (have h := hMB.2.1 .s4; rw [hBS4] at h; exact h)
              | (have h := hMB.2.1 .s5; rw [hBS5] at h; exact h)
              | (have h := hMB.2.1 .s6; rw [hBS6] at h; exact h)
              | (have h := hMB.2.1 .s7; rw [hBS7] at h; exact h)
              | (have h := hMB.2.1 .s8; rw [hBS8] at h; exact h)
              | (have h := hMB.2.1 .s9; rw [hBS9] at h; exact h)
              | (have h := hMB.2.1 .s10; rw [hBS10] at h; exact h)
              | (have h := hMB.2.1 .s11; rw [hBS11] at h; exact h)
          have hPres1 : ∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 404 ≤ a.toNat) →
              (a.toNat < (st.mach.data.regs.get .a0).toNat ∨
                (st.mach.data.regs.get .a0).toNat + 40 ≤ a.toNat) →
              stBr.mach.data.dmem.get? a = stL.mach.data.dmem.get? a := fun a h1 h2 => by
            rw [hDBr, hDD]; apply hPresB a h1; intro tag hTag hWr _
            match tag, hTag with
            | 0, _ => exact h2
            | 1, _ | 2, _ | 3, _ => simp [eB, pow2kBodyCfg] at hWr
          cases m with
          | zero =>
            refine ⟨_, stBr, hB1, by rw [hLBr, hLD, hLB], by rw [hDBr, hDD]; exact hInvB,
              by rw [hDBr, hDD]; exact hNsB, hPcBr,
              by rw [hRBr, hRD, regFile_get_set_of_ne _ (by decide), hSpB],
              by rw [hRBr, hRD, regFile_get_set_of_ne _ (by decide), hS0B], hReg1, hPres1⟩
          | succ m' =>
            have hPcBr' : stBr.mach.pc = pc64 0x6001_059c#32 := by
              simpa [decide_eq_true (Nat.succ_pos m')] using hPcBr
            have hCnt' : (if stBr.mach.data.regs.get .s1 = 0#32 then 2 ^ 32
                else (stBr.mach.data.regs.get .s1).toNat) = m' + 1 := by
              rw [hRBr, hS1D]
              have hS1Lt := (stL.mach.data.regs.get .s1).isLt
              by_cases hz : stL.mach.data.regs.get .s1 = 0#32
              · rw [ite_eq_left hz] at hCnt; rw [hz]; simp only [BitVec.zero_add]
                have hNz : (0xFFFF_FFFF#32 : BitVec 32) ≠ 0#32 := by decide
                rw [ite_eq_right hNz]; change 0xFFFF_FFFF = m' + 1
                exact Nat.succ.inj hCnt
              · rw [ite_eq_right hz] at hCnt
                have hM1Lt : m' + 1 < 2 ^ 32 :=
                  Nat.lt_trans (Nat.lt_succ_self _)
                    (by change m' + 1 + 1 < 2 ^ 32; rw [← hCnt]; exact hS1Lt)
                have hTo : (stL.mach.data.regs.get .s1 + 0xFFFF_FFFF#32).toNat = m' + 1 := by
                  have hEqSum : m' + 1 + 1 + 0xFFFF_FFFF = (m' + 1) + 2 ^ 32 :=
                    (Nat.add_assoc (m' + 1) 1 0xFFFF_FFFF).trans
                      (congrArg ((m' + 1) + ·) (by decide : 1 + 0xFFFF_FFFF = 2 ^ 32))
                  rw [BitVec.toNat_add]; change (_ + 0xFFFF_FFFF) % 2 ^ 32 = m' + 1
                  rw [hCnt, hEqSum, Nat.add_mod_right, Nat.mod_eq_of_lt hM1Lt]
                have hNz : stL.mach.data.regs.get .s1 + 0xFFFF_FFFF#32 ≠ 0#32 := by
                  intro h0; have := congrArg BitVec.toNat h0; rw [hTo] at this; simp at this
                rw [ite_eq_right hNz, hTo]
            obtain ⟨nR, stE, hBR, hLR, hInvE, hNsE, hPcE, hSpE, hS0E, hRegR, hPresR⟩ :=
              ih stBr (Nat.succ_pos m') hCnt' (by rw [hDBr, hDD]; exact hInvB) hPcBr'
                (by rw [hRBr, hRD, regFile_get_set_of_ne _ (by decide), hSpB])
                (by rw [hRBr, hRD, regFile_get_set_of_ne _ (by decide), hS0B])
            exact ⟨_, stE, cl_b_tr hB1 hBR, hLR.trans (by rw [hLBr, hLD, hLB]), hInvE,
              nonSramEq_trans (by rw [hDBr, hDD]; exact hNsB) hNsE, hPcE, hSpE, hS0E,
              fun r hr => (hRegR r hr).trans (hReg1 r hr),
              fun a h1 h2 => (hPresR a h1 h2).trans (hPres1 a h1 h2)⟩
    let k0 :=
      if stPro.mach.data.regs.get .s1 = 0#32 then 2 ^ 32 else (stPro.mach.data.regs.get .s1).toNat
    have hK0Pos : 0 < k0 := by
      dsimp only [k0]; split
      · decide
      · rename_i hNz
        match h : (stPro.mach.data.regs.get .s1).toNat with
        | 0 => exact absurd (BitVec.eq_of_toNat_eq h) hNz
        | _ + 1 => exact Nat.succ_pos _
    obtain ⟨nL, stE, hBL, hLL, hInvE, hNsE, hPcE, hSpE, hS0E, hRegL, hPresL⟩ :=
      hLoop k0 stPro hK0Pos rfl hInvPro
        (by have h := hMPro.1; rw [hPDone, hPPc] at h; exact h)
        (by have h := hMPro.2.1 .sp; rw [hPSp] at h; exact h.2)
        (by have h := hMPro.2.1 .s0; rw [hPS0] at h; simpa [e] using h.2.2)
    -- Step 3: Epilogue (`0x6001_05b8 → ret`, 11 steps, using `e` with `stk[101..103]` preserved!)
    have hSpNw : spBase.toNat + 416 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpSram.2 cl_sram_top_lt
    have hEpiM : AvStateMatches e pow2kEpiInit stE := by
      have hGetE : ∀ r : Reg, pow2kEpiInit.regs.get r =
          match r with
          | .x0 => .lit 0#32 | .x2 => .spOff 272 | .x8 => .argPtr 0 0
          | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4
          | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7
          | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10
          | .x27 => .symCal .s11 | _ => .unk := by
        intro r; cases r <;> rfl
      refine ⟨hPcE, fun r => ?_, fun idx hIdx hNotUnk => ?_⟩
      · rw [hGetE r]; cases r with
        | x0 => exact regFile_get_x0 _ | x2 => exact ⟨by change 272 ≤ 416; decide, hSpE⟩
        | x8 =>
          refine ⟨by decide, Nat.zero_le _, ?_⟩
          dsimp only [e]; simp only [beq_self_eq_true, ↓reduceIte]
          rw [hS0E, BitVec.add_zero]
        | x18 => rw [hRegL .s2 (by simp)]; have h := hMPro.2.1 .s2; rw [hPS2] at h; exact h
        | x19 => rw [hRegL .s3 (by simp)]; have h := hMPro.2.1 .s3; rw [hPS3] at h; exact h
        | x20 => rw [hRegL .s4 (by simp)]; have h := hMPro.2.1 .s4; rw [hPS4] at h; exact h
        | x21 => rw [hRegL .s5 (by simp)]; have h := hMPro.2.1 .s5; rw [hPS5] at h; exact h
        | x22 => rw [hRegL .s6 (by simp)]; have h := hMPro.2.1 .s6; rw [hPS6] at h; exact h
        | x23 => rw [hRegL .s7 (by simp)]; have h := hMPro.2.1 .s7; rw [hPS7] at h; exact h
        | x24 => rw [hRegL .s8 (by simp)]; have h := hMPro.2.1 .s8; rw [hPS8] at h; exact h
        | x25 => rw [hRegL .s9 (by simp)]; have h := hMPro.2.1 .s9; rw [hPS9] at h; exact h
        | x26 => rw [hRegL .s10 (by simp)]; have h := hMPro.2.1 .s10; rw [hPS10] at h; exact h
        | x27 => rw [hRegL .s11 (by simp)]; have h := hMPro.2.1 .s11; rw [hPS11] at h; exact h
        | _ => trivial
      · have hSlotPres : ∀ slot : Nat, 101 ≤ slot → slot ≤ 103 →
            Mem.loadInt stE.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * slot)) 4 =
            Mem.loadInt stPro.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * slot)) 4 :=
              fun slot hs1 hs2 => by
          apply cl_loadInt_of_agree; intro i hi
          have hSpNw := Nat.lt_of_le_of_lt hSpSram.2 cl_sram_top_lt
          have hSl4 : 4 * slot + 4 ≤ 416 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 4 hs2) 4
          have hToSl : (spBase + BitVec.ofNat 32 (4 * slot)).toNat = spBase.toNat + 4 * slot :=
            bv32_add_toNat_no_wrap (Nat.lt_of_le_of_lt
              (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 4) hSl4) _) hSpNw)
          have hToI : (spBase + BitVec.ofNat 32 (4 * slot) + BitVec.ofNat 32 i).toNat =
              spBase.toNat + 4 * slot + i := by
            rw [bv32_add_toNat_no_wrap (hToSl ▸ Nat.lt_of_lt_of_le
              (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hi _) _)
              (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hSl4 _) hSpNw))), hToSl]
          apply hPresL _ (Or.inr (hToI ▸ Nat.le_trans
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hs1) _) (Nat.le_add_right _ _)))
          · rw [hToI]
            rcases hA0Disj with hD | hD
            · exact Or.inr (Nat.le_trans hD (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_add_right _ _)))
            · exact Or.inl (Nat.lt_of_lt_of_le (by
                rw [Nat.add_assoc]
                exact Nat.add_lt_add_left
                  (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hSl4) _) hD)
        have hIdxLt : idx < 4 ^ 6 :=
          Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left idx (by decide : 0 < 4))
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4))
              (Nat.le_trans hIdx (by decide : 416 ≤ 4 ^ 6)))
        by_cases h103 : idx = 103
        · subst h103
          have hG : pow2kEpiInit.stk.get 6 103 = .symRa := by decide
          rw [hG]
          have hP := hMPro.2.2 103 (by change 4 * 103 + 4 ≤ 416; decide) (by rw [hP103]; decide)
          rw [hP103] at hP; obtain ⟨w, hLd, hW⟩ := hP
          exact ⟨w, (hSlotPres 103 (by decide) (by decide)).trans hLd, hW⟩
        · by_cases h102 : idx = 102
          · subst h102
            have hG : pow2kEpiInit.stk.get 6 102 = .symCal .s0 := by decide
            rw [hG]
            have hP := hMPro.2.2 102 (by change 4 * 102 + 4 ≤ 416; decide) (by rw [hP102]; decide)
            rw [hP102] at hP; obtain ⟨w, hLd, hW⟩ := hP
            exact ⟨w, (hSlotPres 102 (by decide) (by decide)).trans hLd, hW⟩
          · by_cases h101 : idx = 101
            · subst h101
              have hG : pow2kEpiInit.stk.get 6 101 = .symCal .s1 := by decide
              rw [hG]
              have hP := hMPro.2.2 101 (by change 4 * 101 + 4 ≤ 416; decide) (by rw [hP101]; decide)
              rw [hP101] at hP; obtain ⟨w, hLd, hW⟩ := hP
              exact ⟨w, (hSlotPres 101 (by decide) (by decide)).trans hLd, hW⟩
            · have hUnk : pow2kEpiInit.stk.get 6 idx = .unk := by
                unfold pow2kEpiInit; dsimp only
                rw [Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (Ne.symm h103),
                    Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (Ne.symm h102),
                    Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (Ne.symm h101), cl_tree4_get_leaf]
              exact absurd hUnk hNotUnk
    have hEpiDec := pow2k_epi_dec
    have hMcS : ∀ s ∈ [avMemcpyAlSummary], AvSummarySound env x (fun p => isCryptoPcB p = true) s :=
      by
      intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
      exact av_memcpy_aligned_sound env
    cases hEpiRes : avRun (avCfgOfSummary avFePow2kSummary) [avMemcpyAlSummary] isCryptoPcB 11
        pow2kEpiInit with
    | none => rw [hEpiRes] at hEpiDec; cases hEpiDec
    | some sEpi =>
      rw [hEpiRes] at hEpiDec; simp only [Option.map_some, Option.some.injEq] at hEpiDec
      obtain ⟨nEpi, stF, hBEpi, hLEpi, hInvF, hNsF, hPresEpi, hMF⟩ :=
        avRun_sound env hE hMcS 11 hInvE hEpiM hEpiRes
      unfold avCheckReturn at hEpiDec; simp only [Bool.and_eq_true, beq_iff_eq] at hEpiDec
      rcases hEpiDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFDone, hFSp⟩, hFS0⟩, hFS1⟩, hFS2⟩, hFS3⟩, hFS4⟩, hFS5⟩,
        hFS6⟩, hFS7⟩, hFS8⟩, hFS9⟩, hFS10⟩, hFS11⟩
      refine ⟨_, stF, cl_b_tr (cl_b_tr hBPro hBL) hBEpi, hLEpi.trans (hLL.trans hLPro),
        hInvF, nonSramEq_trans hNsPro (nonSramEq_trans hNsE hNsF),
        by have h := hMF.1; rw [hFDone] at h; exact h,
        by have h := hMF.2.1 .sp; rw [hFSp] at h; exact h.2, ?_, ?_⟩
      · intro r hr
        simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (have h := hMF.2.1 .s0; rw [hFS0] at h; exact h)
          | (have h := hMF.2.1 .s1; rw [hFS1] at h; exact h)
          | (have h := hMF.2.1 .s2; rw [hFS2] at h; exact h)
          | (have h := hMF.2.1 .s3; rw [hFS3] at h; exact h)
          | (have h := hMF.2.1 .s4; rw [hFS4] at h; exact h)
          | (have h := hMF.2.1 .s5; rw [hFS5] at h; exact h)
          | (have h := hMF.2.1 .s6; rw [hFS6] at h; exact h)
          | (have h := hMF.2.1 .s7; rw [hFS7] at h; exact h)
          | (have h := hMF.2.1 .s8; rw [hFS8] at h; exact h)
          | (have h := hMF.2.1 .s9; rw [hFS9] at h; exact h)
          | (have h := hMF.2.1 .s10; rw [hFS10] at h; exact h)
          | (have h := hMF.2.1 .s11; rw [hFS11] at h; exact h)
      · intro a hOutSp hOutDst
        have hOutArg : ∀ tag < 4, e.argWritable tag = true → 0 < e.argSize tag →
            a.toNat < (e.argBase tag).toNat ∨ (e.argBase tag).toNat + e.argSize tag ≤ a.toNat := by
          intro tag hTag hWr _
          match tag, hTag with
          | 0, _ => exact hOutDst
          | 1, _ | 2, _ | 3, _ => simp [e, avCfgOfSummary, avFePow2kSummary] at hWr
        exact (hPresEpi a hOutSp hOutArg).trans
          ((hPresL a (hOutSp.imp id (Nat.le_trans (Nat.add_le_add_left (by decide) _)))
            hOutDst).trans
           (hPresPro a hOutSp hOutArg))

public theorem av_fe_pow22501_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avFePow22501Summary :=
  av_prove_summary env (summs := [avFeSquareSummary, avFeMulSummary, avFePow2kSummary,
    avMemcpyAlSummary])
    avFePow22501Summary 866 rfl rfl (by decide) (by decide)
    (fun s h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact av_fe_square_sound env
      · exact av_fe_mul_sound env
      · exact av_fe_pow2k_sound env
      · exact av_memcpy_aligned_sound env)
    (by decide +kernel)

public theorem avBaseSumms_sound (env : MmioEnv 32) {x : BitVec 32} :
    ∀ s ∈ avBaseSumms, AvSummarySound env x (fun p => isCryptoPcB p = true) s := by
  intro s h
  simp only [avBaseSumms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact av_black_box_sound env
  · exact av_memcpy_aligned_sound env
  · exact av_memset_aligned_sound env
  · exact av_fe_square_sound env
  · exact av_fe_mul_sound env
  · exact av_fe_sub_sound env
  · exact av_fe_neg_sound env
  · exact av_fe_cond_assign_sound env
  · exact av_fe_to_bytes_sound env
  · exact av_fe_ct_eq_sound env
  · exact av_fe_pow2k_sound env
  · exact av_fe_pow22501_sound env

/-! ## 5. Reusable Two-Arm Branch Summary Combinator & `DECOMP` Proof -/

public theorem av_prove_branch_summary_cont (env : MmioEnv 32) {x : BitVec 32}
    {summs : List AvSummary} (sm : AvSummary) (sd : AvState)
    (stepsT stepsF : Nat) (brPc pcT pcF : BitVec 32) (brSz : Nat)
    (r1 r2 : Reg) (imm : Int64) (isBeq : Bool)
    (hNoMc : sm.isMemcpyAl = false) (hNoMs : sm.isMemsetAl = false)
    (hStkLe : sm.stkNeed ≤ 16384)
    (hModes : sm.a0Mode ≤ 4 ∧ sm.a1Mode ≤ 2 ∧ sm.a2Mode ≤ 2)
    (hSumms : ∀ s ∈ summs, AvSummarySound env x (fun p => isCryptoPcB p = true) s)
    (hdBr : boot0FetchDecode brPc =
      some (brSz, ⟨if isBeq then .BEQ r1 r2 (.int64 imm) else .BNE r1 r2 (.int64 imm)⟩))
    (hPcT : brPc + imm.toBitVec.setWidth 32 = pcT)
    (hPcF : brPc + BitVec.ofNat 32 brSz = pcF)
    (hAvBr : isCryptoPcB brPc = true)
    (hAlT : pcT.toNat % 2 = 0) (hAlF : pcF.toNat % 2 = 0)
    (hNotDone : sd.done = false) (hSdPc : sd.pc = brPc)
    (hPre : ∀ {e : AvEnv} {st : MmioState 32},
      AvEnvValid e → AvCfg.ofEnv e = avCfgOfSummary sm →
      FiveCoreRealMemInv x st.mach.data.dmem →
      AvStateMatches e (avInitOfSummary sm) st →
      ∃ (n1 : Nat) (st1 : MmioState 32),
        Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n1 st st1 ∧
        st1.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st1.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st1.mach.data.dmem ∧
        AvMemPreserved e st.mach.data.dmem st1.mach.data.dmem ∧
        AvStateMatches e sd st1)
    (hRunT : (avRun (avCfgOfSummary sm) summs isCryptoPcB stepsT { sd with pc := pcT }).map
      (avCheckReturn sm.stkNeed) = some true)
    (hRunF : (avRun (avCfgOfSummary sm) summs isCryptoPcB stepsF { sd with pc := pcF }).map
      (avCheckReturn sm.stkNeed) = some true) :
    AvSummarySound env x (fun p => isCryptoPcB p = true) sm := by
  intro st spBase ra dstOpt hInv hPc hSp hSpAl hNeedAl hSpSram hRa hRaAl hArgs
  simp only [hNoMc, hNoMs, Bool.false_eq_true, ↓reduceIte] at hArgs
  rcases hArgs with ⟨hA0, hA1, hA2, hDstEq⟩
  subst hDstEq
  let e : AvEnv :=
    { spBase := spBase, stkBytes := sm.stkNeed, ra := ra, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then st.mach.data.regs.get .a0
        else if t == 1 then st.mach.data.regs.get .a1 else st.mach.data.regs.get .a2
    , argSize := (avCfgOfSummary sm).argSize
    , argWritable := (avCfgOfSummary sm).argWritable
    , argAlign4 := (avCfgOfSummary sm).argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨hSpAl, hNeedAl, hStkLe, hSpSram, hRaAl, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ =>
      rcases hm : sm.a0Mode with _ | _ | _ | _ | _ | m'
      · simp [e, avCfgOfSummary, hm] at hPos
      · simp only [e, avCfgOfSummary, hm, beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false from rfl, show (1 == 3) = false from rfl,
          show (1 == 4) = false from rfl, Bool.false_eq_true, Bool.or_false] at hA0 ⊢
        exact ⟨fun _ => hA0.1, hA0.2⟩
      · simp only [e, avCfgOfSummary, hm, beq_self_eq_true, ↓reduceIte,
          show (2 == 0) = false from rfl, show (2 == 3) = false from rfl,
          show (2 == 4) = false from rfl, show (2 == 1) = false from rfl,
          Bool.false_eq_true, Bool.or_false] at hA0 ⊢
        exact ⟨(fun h => by cases h), hA0⟩
      · simp only [e, avCfgOfSummary, hm, beq_self_eq_true, ↓reduceIte,
          show (3 == 0) = false from rfl, show (3 == 4) = false from rfl,
          show (3 == 1) = false from rfl, Bool.false_eq_true, Bool.true_or, Bool.or_true] at hA0 ⊢
        exact ⟨fun _ => hA0.1, hA0.2.1, hA0.2.2⟩
      · simp only [e, avCfgOfSummary, hm, beq_self_eq_true, ↓reduceIte,
          show (4 == 0) = false from rfl, show (4 == 3) = false from rfl,
          show (4 == 1) = false from rfl, Bool.false_eq_true, Bool.or_true, Bool.or_false] at hA0 ⊢
        exact ⟨(fun h => by cases h), hA0.1, hA0.2⟩
      · exact absurd (hm ▸ hModes.1) cl_absurd_le4
    | 1, _ =>
      rcases hm : sm.a1Mode with _ | _ | _ | m'
      · simp [e, avCfgOfSummary, hm] at hPos
      · simp only [e, avCfgOfSummary, hm, show (1 == 0) = false from rfl,
          show (1 == 1) = true from rfl, ↓reduceIte, Bool.false_eq_true] at hA1 ⊢
        exact ⟨fun _ => hA1.1, hA1.2⟩
      · simp only [e, avCfgOfSummary, hm, show (1 == 0) = false from rfl,
          show (1 == 1) = true from rfl, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, ↓reduceIte, Bool.false_eq_true] at hA1 ⊢
        exact ⟨(fun h => by cases h), hA1⟩
      · exact absurd (hm ▸ hModes.2.1) cl_absurd_le2
    | 2, _ =>
      rcases hm : sm.a2Mode with _ | _ | _ | m'
      · simp [e, avCfgOfSummary, hm] at hPos
      · simp only [e, avCfgOfSummary, hm, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
          show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
          ↓reduceIte, Bool.false_eq_true] at hA2 ⊢
        exact ⟨fun _ => hA2.1, hA2.2⟩
      · simp only [e, avCfgOfSummary, hm, show (2 == 0) = false from rfl,
          show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
          ↓reduceIte, Bool.false_eq_true] at hA2 ⊢
        exact ⟨(fun h => by cases h), hA2⟩
      · exact absurd (hm ▸ hModes.2.2) cl_absurd_le2
    | 3, _ => simp [e, avCfgOfSummary] at hPos
  have hInitM : AvStateMatches e (avInitOfSummary sm) st := by
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 => exact ⟨Nat.le_refl _, hSp⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | x10 =>
      change (avArgInit sm.a0Mode 0).Matches e (st.mach.data.regs.get .a0)
      rcases hm : sm.a0Mode with _ | _ | _ | _ | _ | m'
      · trivial
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact absurd (hm ▸ hModes.1) cl_absurd_le4
    | x11 =>
      change (avArgInit sm.a1Mode 1).Matches e (st.mach.data.regs.get .a1)
      rcases hm : sm.a1Mode with _ | _ | _ | m'
      · trivial
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact absurd (hm ▸ hModes.2.1) cl_absurd_le2
    | x12 =>
      change (avArgInit sm.a2Mode 2).Matches e (st.mach.data.regs.get .a2)
      rcases hm : sm.a2Mode with _ | _ | _ | m'
      · trivial
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      · exact absurd (hm ▸ hModes.2.2) cl_absurd_le2
    | _ => trivial
  cases hT : avRun (avCfgOfSummary sm) summs isCryptoPcB stepsT { sd with pc := pcT } with
  | none => rw [hT] at hRunT; cases hRunT
  | some sT =>
    rw [hT] at hRunT; simp only [Option.map_some, Option.some.injEq] at hRunT
    cases hF : avRun (avCfgOfSummary sm) summs isCryptoPcB stepsF { sd with pc := pcF } with
    | none => rw [hF] at hRunF; cases hRunF
    | some sF =>
      rw [hF] at hRunF; simp only [Option.map_some, Option.some.injEq] at hRunF
      obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1⟩ := hPre hE rfl hInv hInitM
      have hPc1 : st1.mach.pc = pc64 brPc := by
        have h := hM1.1; rw [hNotDone, hSdPc] at h; exact h
      let cond := if isBeq then (st1.mach.data.regs.get r1 == st1.mach.data.regs.get r2)
                  else (st1.mach.data.regs.get r1 != st1.mach.data.regs.get r2)
      have hOp : (∃ a b, (if isBeq then Operation.BEQ r1 r2 (.int64 imm)
            else Operation.BNE r1 r2 (.int64 imm)) =
          Operation.BEQ a b (.int64 imm) ∧
          (st1.mach.data.regs.get a == st1.mach.data.regs.get b) = cond) ∨
          (∃ a b, (if isBeq then Operation.BEQ r1 r2 (.int64 imm)
            else Operation.BNE r1 r2 (.int64 imm)) =
          Operation.BNE a b (.int64 imm) ∧
          (st1.mach.data.regs.get a != st1.mach.data.regs.get b) = cond) ∨
          (∃ a b, (if isBeq then Operation.BEQ r1 r2 (.int64 imm)
            else Operation.BNE r1 r2 (.int64 imm)) =
          Operation.BLTU a b (.int64 imm) ∧
          (st1.mach.data.regs.get a).ult (st1.mach.data.regs.get b) = cond) ∨
          (∃ a b, (if isBeq then Operation.BEQ r1 r2 (.int64 imm)
            else Operation.BNE r1 r2 (.int64 imm)) =
          Operation.BGEU a b (.int64 imm) ∧
          (!(st1.mach.data.regs.get a).ult (st1.mach.data.regs.get b)) = cond) := by
        cases isBeq
        · exact Or.inr (Or.inl ⟨r1, r2, rfl, rfl⟩)
        · exact Or.inl ⟨r1, r2, rfl, rfl⟩
      obtain ⟨st2, hSt2, hL2, hPc2, hD2, hR2⟩ := cl_step_br env hPc1 hdBr
        (cond := cond) (by cases cond <;> simp [hPcT, hPcF, hAlT, hAlF]) hOp
      have hBBr := cl_b_tr hB1 (cl_boot0_step_avoids hPc1 hAvBr hSt2)
      have hFin : ∀ (sFin : AvState) (n2 : Nat) (stFin : MmioState 32),
          Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n2 st2 stFin →
          stFin.mmioLog = st2.mmioLog → FiveCoreRealMemInv x stFin.mach.data.dmem →
          NonSramEq st2.mach.data.dmem stFin.mach.data.dmem →
          AvMemPreserved e st2.mach.data.dmem stFin.mach.data.dmem →
          AvStateMatches e sFin stFin → avCheckReturn sm.stkNeed sFin = true →
          ∃ (n : Nat) (st' : MmioState 32),
            Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
            st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
            NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧ st'.mach.pc = pc64 ra ∧
            st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 sm.stkNeed ∧
            (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
            (∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + sm.stkNeed ≤ a.toNat) →
              (match (if (sm.a0Mode == 3 || sm.a0Mode == 4) = true then
                        some (st.mach.data.regs.get .a0, sm.sz0) else none) with
               | none => True
               | some (db, dl) => a.toNat < db.toNat ∨ db.toNat + dl ≤ a.toNat) →
              st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
        intro sFin n2 stFin hB2 hLFin hInvF hNsF hPresF hMF hChk
        unfold avCheckReturn at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk
        rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDone, hSpF⟩, hS0⟩, hS1⟩, hS2⟩, hS3⟩, hS4⟩, hS5⟩,
          hS6⟩, hS7⟩, hS8⟩, hS9⟩, hS10⟩, hS11⟩
        refine ⟨_, stFin, cl_b_tr hBBr hB2, hLFin.trans (hL2.trans hL1), hInvF,
          nonSramEq_trans hNs1 (hD2.symm ▸ hNsF),
          by have h := hMF.1; rw [hDone] at h; exact h,
          by have h := hMF.2.1 .sp; rw [hSpF] at h; exact h.2, ?_, ?_⟩
        · intro r hr
          simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (have h := hMF.2.1 .s0; rw [hS0] at h; exact h)
            | (have h := hMF.2.1 .s1; rw [hS1] at h; exact h)
            | (have h := hMF.2.1 .s2; rw [hS2] at h; exact h)
            | (have h := hMF.2.1 .s3; rw [hS3] at h; exact h)
            | (have h := hMF.2.1 .s4; rw [hS4] at h; exact h)
            | (have h := hMF.2.1 .s5; rw [hS5] at h; exact h)
            | (have h := hMF.2.1 .s6; rw [hS6] at h; exact h)
            | (have h := hMF.2.1 .s7; rw [hS7] at h; exact h)
            | (have h := hMF.2.1 .s8; rw [hS8] at h; exact h)
            | (have h := hMF.2.1 .s9; rw [hS9] at h; exact h)
            | (have h := hMF.2.1 .s10; rw [hS10] at h; exact h)
            | (have h := hMF.2.1 .s11; rw [hS11] at h; exact h)
        · intro a hOutSp hOutDst
          have hOutArg : ∀ tag < 4, e.argWritable tag = true → 0 < e.argSize tag →
              a.toNat < (e.argBase tag).toNat ∨
              (e.argBase tag).toNat + e.argSize tag ≤ a.toNat := by
            intro tag hTag hWr _
            match tag, hTag with
            | 0, _ =>
              dsimp only [e, avCfgOfSummary] at hWr ⊢
              simp only [beq_self_eq_true, ↓reduceIte] at hWr ⊢
              have hNz : (sm.a0Mode == 0) = false := by
                cases h0 : (sm.a0Mode == 0); · rfl
                · have := beq_iff_eq.mp h0; simp [this] at hWr
              simp only [hNz, Bool.false_eq_true, ↓reduceIte]
              rw [hWr] at hOutDst; exact hOutDst
            | 1, _ | 2, _ | 3, _ => simp [e, avCfgOfSummary] at hWr
          exact (hPresF a hOutSp hOutArg).trans (hD2.symm ▸ hPres1 a hOutSp hOutArg)
      cases hCondVal : cond with
      | true =>
        rw [hCondVal] at hPc2; simp only [↓reduceIte, hPcT] at hPc2
        have hM2 : AvStateMatches e { sd with pc := pcT } st2 :=
          ⟨by dsimp only; rw [hNotDone]; exact hPc2, hR2.symm ▸ hM1.2.1, hD2.symm ▸ hM1.2.2⟩
        obtain ⟨n2, stF, hB2, hLF, hInvF, hNsF, hPresF, hMF⟩ :=
          avRun_sound env hE hSumms stepsT (hD2.symm ▸ hInv1) hM2 hT
        exact hFin sT n2 stF hB2 hLF hInvF hNsF hPresF hMF hRunT
      | false =>
        rw [hCondVal] at hPc2; simp only [Bool.false_eq_true, ↓reduceIte, hPcF] at hPc2
        have hM2 : AvStateMatches e { sd with pc := pcF } st2 :=
          ⟨by dsimp only; rw [hNotDone]; exact hPc2, hR2.symm ▸ hM1.2.1, hD2.symm ▸ hM1.2.2⟩
        obtain ⟨n2, stF, hB2, hLF, hInvF, hNsF, hPresF, hMF⟩ :=
          avRun_sound env hE hSumms stepsF (hD2.symm ▸ hInv1) hM2 hF
        exact hFin sF n2 stF hB2 hLF hInvF hNsF hPresF hMF hRunF

public theorem av_prove_branch_summary (env : MmioEnv 32) {x : BitVec 32}
    {summs : List AvSummary} (sm : AvSummary)
    (steps1 stepsT stepsF : Nat) (brPc pcT pcF : BitVec 32) (brSz : Nat)
    (r1 r2 : Reg) (imm : Int64) (isBeq : Bool)
    (hNoMc : sm.isMemcpyAl = false) (hNoMs : sm.isMemsetAl = false)
    (hStkLe : sm.stkNeed ≤ 16384)
    (hModes : sm.a0Mode ≤ 4 ∧ sm.a1Mode ≤ 2 ∧ sm.a2Mode ≤ 2)
    (hSumms : ∀ s ∈ summs, AvSummarySound env x (fun p => isCryptoPcB p = true) s)
    (hdBr : boot0FetchDecode brPc =
      some (brSz, ⟨if isBeq then .BEQ r1 r2 (.int64 imm) else .BNE r1 r2 (.int64 imm)⟩))
    (hPcT : brPc + imm.toBitVec.setWidth 32 = pcT)
    (hPcF : brPc + BitVec.ofNat 32 brSz = pcF)
    (hAvBr : isCryptoPcB brPc = true)
    (hAlT : pcT.toNat % 2 = 0) (hAlF : pcF.toNat % 2 = 0)
    (hRun : (avRun (avCfgOfSummary sm) summs isCryptoPcB steps1 (avInitOfSummary sm)).bind
      (fun sd =>
        if !sd.done && (sd.pc == brPc) then
          (avRun (avCfgOfSummary sm) summs isCryptoPcB stepsT { sd with pc := pcT }).bind
            (fun sT =>
              (avRun (avCfgOfSummary sm) summs isCryptoPcB stepsF { sd with pc := pcF }).map
                (fun sF => avCheckReturn sm.stkNeed sT && avCheckReturn sm.stkNeed sF))
        else none) = some true) :
    AvSummarySound env x (fun p => isCryptoPcB p = true) sm := by
  cases h1 : avRun (avCfgOfSummary sm) summs isCryptoPcB steps1 (avInitOfSummary sm) with
  | none => rw [h1] at hRun; cases hRun
  | some sd =>
    rw [h1] at hRun; dsimp only [Option.bind] at hRun
    split at hRun
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
      cases hT : avRun (avCfgOfSummary sm) summs isCryptoPcB stepsT { sd with pc := pcT } with
      | none => rw [hT] at hRun; cases hRun
      | some sT =>
        rw [hT] at hRun; dsimp only [Option.bind] at hRun
        cases hF : avRun (avCfgOfSummary sm) summs isCryptoPcB stepsF { sd with pc := pcF } with
        | none => rw [hF] at hRun; cases hRun
        | some sF =>
          rw [hF] at hRun
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true] at hRun
          exact av_prove_branch_summary_cont env sm sd stepsT stepsF brPc pcT pcF brSz r1 r2 imm
            isBeq hNoMc hNoMs hStkLe hModes hSumms hdBr hPcT hPcF hAvBr hAlT hAlF hCond.1 hCond.2
            (fun hE hCfg hInv hM0 => avRun_sound env hE hSumms steps1 hInv hM0 (hCfg.symm ▸ h1))
            (by rw [hT]; simp [hRun.1]) (by rw [hF]; simp [hRun.2])
    · cases hRun

private def dcCk1_pc : BitVec 32 := 0x6000f456#32
private def dcCk1_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x600113c0#32), (.sp, .spOff 1680), (.a0, .spOff 2000), (.a1, .spOff 1800),
   (.a4, .lit 0x03ffffff#32), (.s10, .symCal .s10), (.s11, .symCal .s11)]
private def dcCk1_stk : List (Nat × AvVal) :=
  [(425, .argPtr 0 0), (601, .symCal .s9), (602, .symCal .s8), (603, .symCal .s7),
   (604, .symCal .s6), (605, .symCal .s5), (606, .symCal .s4), (607, .symCal .s3),
   (608, .symCal .s2), (609, .symCal .s1), (610, .symCal .s0), (611, .symRa)]
private def dcCk1_st : AvState :=
  ⟨dcCk1_pc, false, avMkRegs dcCk1_regs, avMkStk dcCk1_stk⟩

private def dcCk2_pc : BitVec 32 := 0x6000f37e#32
private def dcCk2_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x6001144a#32), (.sp, .spOff 1680), (.a0, .spOff 2040), (.a1, .spOff 1800),
   (.s10, .symCal .s10), (.s11, .symCal .s11)]
private def dcCk2_stk : List (Nat × AvVal) :=
  [(425, .argPtr 0 0), (426, .spOff 2164), (427, .lit 0x60016858#32), (601, .symCal .s9),
   (602, .symCal .s8), (603, .symCal .s7), (604, .symCal .s6), (605, .symCal .s5),
   (606, .symCal .s4), (607, .symCal .s3), (608, .symCal .s2), (609, .symCal .s1),
   (610, .symCal .s0), (611, .symRa)]
private def dcCk2_st : AvState :=
  ⟨dcCk2_pc, false, avMkRegs dcCk2_regs, avMkStk dcCk2_stk⟩

private def dcCk3_pc : BitVec 32 := 0x60010fd2#32
private def dcCk3_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x60011508#32), (.sp, .spOff 1584), (.s0, .lit 0x60016858#32), (.s1, .spOff 2164),
   (.a0, .spOff 2364), (.s2, .argPtr 0 0), (.s10, .symCal .s10), (.s11, .symCal .s11)]
private def dcCk3_stk : List (Nat × AvVal) :=
  [(451, .lit 0x00000000#32), (455, .lit 0x00000000#32), (457, .lit 0x00000000#32),
   (459, .lit 0x00000000#32), (463, .lit 0x00000000#32), (465, .lit 0x00000000#32),
   (467, .lit 0x00000000#32), (469, .lit 0x00000000#32), (601, .symCal .s9), (602, .symCal .s8),
   (603, .symCal .s7), (604, .symCal .s6), (605, .symCal .s5), (606, .symCal .s4),
   (607, .symCal .s3), (608, .symCal .s2), (609, .symCal .s1), (610, .symCal .s0), (611, .symRa)]
private def dcCk3_st : AvState :=
  ⟨dcCk3_pc, false, avMkRegs dcCk3_regs, avMkStk dcCk3_stk⟩

private def dcCk4_pc : BitVec 32 := 0x6000f470#32
private def dcCk4_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x60011060#32), (.sp, .spOff 1552), (.a0, .spOff 1664), (.a1, .spOff 1584),
   (.a4, .lit 0x03ffffff#32), (.a5, .lit 0x02000000#32), (.s10, .symCal .s10),
   (.s11, .symCal .s11), (.t5, .lit 0x00000000#32)]
private def dcCk4_stk : List (Nat × AvVal) :=
  [(393, .argPtr 0 0), (394, .spOff 2164), (395, .spOff 2084), (397, .lit 0x00000000#32),
   (399, .lit 0x00000000#32), (401, .lit 0x00000000#32), (403, .lit 0x00000000#32),
   (405, .lit 0x00000000#32), (407, .lit 0x00000000#32), (409, .lit 0x00000000#32),
   (411, .lit 0x00000000#32), (413, .lit 0x00000000#32), (415, .lit 0x00000000#32),
   (426, .lit 0x60016858#32), (427, .lit 0x60011520#32), (451, .lit 0x00000000#32),
   (455, .lit 0x00000000#32), (457, .lit 0x00000000#32), (459, .lit 0x00000000#32),
   (463, .lit 0x00000000#32), (465, .lit 0x00000000#32), (467, .lit 0x00000000#32),
   (469, .lit 0x00000000#32), (601, .symCal .s9), (602, .symCal .s8), (603, .symCal .s7),
   (604, .symCal .s6), (605, .symCal .s5), (606, .symCal .s4), (607, .symCal .s3),
   (608, .symCal .s2), (609, .symCal .s1), (610, .symCal .s0), (611, .symRa)]
private def dcCk4_st : AvState :=
  ⟨dcCk4_pc, false, avMkRegs dcCk4_regs, avMkStk dcCk4_stk⟩

private def dcCk5_pc : BitVec 32 := 0x60013e82#32
private def dcCk5_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x600115e0#32), (.sp, .spOff 1696), (.t1, .lit 0x60013df4#32), (.s0, .spOff 2043),
   (.a0, .spOff 2043), (.a1, .spOff 2244), (.a2, .lit 0x00000028#32), (.a3, .mod4 1),
   (.a6, .lit 0x00000001#32), (.s2, .argPtr 0 0), (.s10, .symCal .s10), (.s11, .symCal .s11),
   (.t6, .spOff 2044)]
private def dcCk5_stk : List (Nat × AvVal) :=
  [(397, .lit 0x00000000#32), (401, .lit 0x00000000#32), (403, .lit 0x00000000#32),
   (405, .lit 0x00000000#32), (409, .lit 0x00000000#32), (411, .lit 0x00000000#32),
   (413, .lit 0x00000000#32), (415, .lit 0x00000000#32), (427, .spOff 2043),
   (463, .lit 0x00000000#32), (465, .lit 0x00000000#32), (467, .lit 0x00000000#32),
   (469, .lit 0x00000000#32), (601, .symCal .s9), (602, .symCal .s8), (603, .symCal .s7),
   (604, .symCal .s6), (605, .symCal .s5), (606, .symCal .s4), (607, .symCal .s3),
   (608, .symCal .s2), (609, .symCal .s1), (610, .symCal .s0), (611, .symRa)]
private def dcCk5_st : AvState :=
  ⟨dcCk5_pc, false, avMkRegs dcCk5_regs, avMkStk dcCk5_stk⟩

private def dcCk6_pc : BitVec 32 := 0x60011622#32
private def dcCk6_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 1712), (.s0, .spOff 1840), (.s2, .argPtr 0 0), (.s10, .symCal .s10),
   (.s11, .symCal .s11)]
private def dcCk6_stk : List (Nat × AvVal) :=
  [(397, .lit 0x00000000#32), (401, .lit 0x00000000#32), (403, .lit 0x00000000#32),
   (405, .lit 0x00000000#32), (409, .lit 0x00000000#32), (411, .lit 0x00000000#32),
   (413, .lit 0x00000000#32), (415, .lit 0x00000000#32), (601, .symCal .s9), (602, .symCal .s8),
   (603, .symCal .s7), (604, .symCal .s6), (605, .symCal .s5), (606, .symCal .s4),
   (607, .symCal .s3), (608, .symCal .s2), (609, .symCal .s1), (610, .symCal .s0), (611, .symRa)]
private def dcCk6_st : AvState :=
  ⟨dcCk6_pc, false, avMkRegs dcCk6_regs, avMkStk dcCk6_stk⟩

private theorem dc_ck1 :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 405
      (avInitOfSummary avDecompSummary)).map
      (fun s => avStateCovers s dcCk1_pc false dcCk1_regs dcCk1_stk) = some true := by
  decide +kernel

private theorem dc_ck2 :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 405 dcCk1_st).map
      (fun s => avStateCovers s dcCk2_pc false dcCk2_regs dcCk2_stk) = some true := by
  decide +kernel

private theorem dc_ck3 :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 405 dcCk2_st).map
      (fun s => avStateCovers s dcCk3_pc false dcCk3_regs dcCk3_stk) = some true := by
  decide +kernel

private theorem dc_ck4 :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 405 dcCk3_st).map
      (fun s => avStateCovers s dcCk4_pc false dcCk4_regs dcCk4_stk) = some true := by
  decide +kernel

private theorem dc_ck5 :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 405 dcCk4_st).map
      (fun s => avStateCovers s dcCk5_pc false dcCk5_regs dcCk5_stk) = some true := by
  decide +kernel

private theorem dc_ck6 :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 389 dcCk5_st).map
      (fun s => avStateCovers s dcCk6_pc false dcCk6_regs dcCk6_stk) = some true := by
  decide +kernel

private theorem dc_armT :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 15
      { dcCk6_st with pc := 0x6001_16b6#32 }).map
      (avCheckReturn avDecompSummary.stkNeed) = some true := by decide +kernel

private theorem dc_armF :
    (avRun (avCfgOfSummary avDecompSummary) avBaseSumms isCryptoPcB 308
      { dcCk6_st with pc := 0x6001_1624#32 }).map
      (avCheckReturn avDecompSummary.stkNeed) = some true := by decide +kernel

public theorem av_decomp_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avDecompSummary :=
  av_prove_branch_summary_cont env (summs := avBaseSumms) avDecompSummary dcCk6_st 15 308
    0x6001_1622#32 0x6001_16b6#32 0x6001_1624#32 2 .s1 .x0 148 true
    rfl rfl (by decide) (by decide) (avBaseSumms_sound env)
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (fun hE hCfg hInv hM0 => by
      have hS := avBaseSumms_sound env (x := x)
      obtain ⟨_, _, hB1, hL1, hI1, hN1, hP1, hM1⟩ :=
        avRun_checkpoint_step env hE hS hInv hM0 (hCfg.symm ▸ dc_ck1)
      obtain ⟨_, _, hB2, hL2, hI2, hN2, hP2, hM2⟩ :=
        avRun_checkpoint_trans env hE hS hB1 hL1 hI1 hN1 hP1 hM1 (hCfg.symm ▸ dc_ck2)
      obtain ⟨_, _, hB3, hL3, hI3, hN3, hP3, hM3⟩ :=
        avRun_checkpoint_trans env hE hS hB2 hL2 hI2 hN2 hP2 hM2 (hCfg.symm ▸ dc_ck3)
      obtain ⟨_, _, hB4, hL4, hI4, hN4, hP4, hM4⟩ :=
        avRun_checkpoint_trans env hE hS hB3 hL3 hI3 hN3 hP3 hM3 (hCfg.symm ▸ dc_ck4)
      obtain ⟨_, _, hB5, hL5, hI5, hN5, hP5, hM5⟩ :=
        avRun_checkpoint_trans env hE hS hB4 hL4 hI4 hN4 hP4 hM4 (hCfg.symm ▸ dc_ck5)
      exact avRun_checkpoint_trans env hE hS hB5 hL5 hI5 hN5 hP5 hM5 (hCfg.symm ▸ dc_ck6))
    dc_armT dc_armF

/-! ## 6. Tier-0 Axiom Hygiene Guard (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.av_decomp_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms av_decomp_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
