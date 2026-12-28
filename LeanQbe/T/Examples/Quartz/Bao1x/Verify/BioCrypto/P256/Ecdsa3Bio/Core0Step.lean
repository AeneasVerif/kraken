/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Base
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 `C0Reach` Symbolic Stepping & Aliasing-Safe Memory Kit (`P256.Ecdsa3Bio.Core0Step`)

Reusable `CTByteSem` (`CtProfile.bao1x`) and `CoreIoExec 0` stepping primitives on `c0TextBytes`:
1. Aliasing-safe read-only `HasWord32`, `HasWords32`, `HasHalf16`, plus `hasWord32_storeInt_of_ne`
   (preserving read-only words across aligned `SW` to any distinct aligned address) and
   `words32At_*`.
2. `C0Reach` (`refl`, `trans`, `loop_nat`, `toCoreIoExec`), 1-step `step_fetch` via O(N)
   `checkPureBlockHws`, `step_alu` / `step_aluList`, `step_lw`, `step_lh`, `step_sw_words`,
   `step_jal`, `step_jalr`, `step_beq`, `step_bne`, `step_blt`, `step_bge`.
3. `coreIoExec_addi_fifoPop` for the two `ADDI rd x16 0` instructions inside `fe_mul`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Read-Only Aliasing-Safe Memory Predicates & Word-Array Splitting -/

/-- `dm` contains 32-bit little-endian word `w` at `a` (read-only; permits arbitrary aliasing). -/
def HasWord32 (dm : Mem 32) (a : BitVec 32) (w : BitVec 32) : Prop :=
  dm.loadBytes a 4 = some (UInt32.ofBitVec w).toBytes

/-- `dm` contains 16-bit little-endian halfword `h` at `a` (read-only). -/
def HasHalf16 (dm : Mem 32) (a : BitVec 32) (h : BitVec 16) : Prop :=
  dm.loadBytes a 2 = some (UInt16.ofBitVec h).toBytes

/-- `dm` contains contiguous 32-bit word array `ws` at `a` (read-only). -/
def HasWords32 (dm : Mem 32) (a : BitVec 32) (ws : List (BitVec 32)) : Prop :=
  ∀ k (hk : k < ws.length), HasWord32 dm (a + BitVec.ofNat 32 (4 * k)) ws[k]

theorem hasWord32_of_sep {dm : Mem 32} {a w : BitVec 32} {R : Mem 32 → Prop}
    (h : dm =⋆ Eq ((UInt32.ofBitVec w).At a) ⋆ R) : HasWord32 dm a w :=
  Mem.loadBytes_sep (UInt32.ofBitVec w).toBytes a 4 R dm h (UInt32.toBytes_length _) (by decide)

theorem hasHalf16_of_sep {dm : Mem 32} {a : BitVec 32} {h16 : BitVec 16} {R : Mem 32 → Prop}
    (h : dm =⋆ Eq ((UInt16.ofBitVec h16).At a) ⋆ R) : HasHalf16 dm a h16 :=
  Mem.loadBytes_sep (UInt16.ofBitVec h16).toBytes a 2 R dm h (UInt16.toBytes_length _) (by decide)

theorem words32At_split {ws : List (BitVec 32)} {a : BitVec 32} {i : Nat}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    Eq ((words32ToBytes ws).At a) =
      Eq ((words32ToBytes (ws.take i)).At a) ⋆
      Eq ((UInt32.ofBitVec (ws[i]'hi)).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      Eq ((words32ToBytes (ws.drop (i + 1))).At (a + BitVec.ofNat 32 (4 * (i + 1)))) := by
  have hsplit : ws = ws.take i ++ ws[i] :: ws.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlhs : Eq ((words32ToBytes ws).At a) =
      Eq ((words32ToBytes (ws.take i ++ ws[i] :: ws.drop (i + 1))).At a) :=
    congrArg (fun l => Eq ((words32ToBytes l).At a)) hsplit
  rw [hlhs, words32At_append _ _ _ (by simp [List.length_take, List.length_drop]; omega),
    words32At_cons _ _ _ (by simp [List.length_drop]; omega),
    List.length_take_of_le (Nat.le_of_lt hi)]
  have haddr : a + BitVec.ofNat 32 (4 * i) + 4#32 = a + BitVec.ofNat 32 (4 * (i + 1)) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega]
  rw [haddr]
  ext m
  constructor <;> (intro h; ecancel)

theorem hasWords32_of_sep {dm : Mem 32} {a : BitVec 32} {ws : List (BitVec 32)}
    {R : Mem 32 → Prop} (h : dm =⋆ Eq ((words32ToBytes ws).At a) ⋆ R)
    (hfit : 4 * ws.length ≤ 2 ^ 32) : HasWords32 dm a ws := by
  intro k hk
  rw [words32At_split hk hfit] at h
  exact hasWord32_of_sep (R := Eq ((words32ToBytes (ws.take k)).At a) ⋆
    Eq ((words32ToBytes (ws.drop (k + 1))).At (a + BitVec.ofNat 32 (4 * (k + 1)))) ⋆ R)
    (by ecancel)

theorem words32At_set {ws : List (BitVec 32)} {a : BitVec 32} {i : Nat} {v : BitVec 32}
    (hi : i < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    Eq ((words32ToBytes (ws.set i v)).At a) =
      Eq ((words32ToBytes (ws.take i)).At a) ⋆
      Eq ((UInt32.ofBitVec v).At (a + BitVec.ofNat 32 (4 * i))) ⋆
      Eq ((words32ToBytes (ws.drop (i + 1))).At (a + BitVec.ofNat 32 (4 * (i + 1)))) := by
  have hlen : (ws.set i v).length = ws.length := List.length_set
  have hsp := words32At_split (ws := ws.set i v) (a := a) (i := i) (by omega) (by omega)
  rwa [List.take_set_of_le (Nat.le_refl i), List.drop_set_of_lt (Nat.lt_succ_self i),
    List.getElem_set_self] at hsp

/-- Extract the `k`-th word cell from `HasWords32 dm a ws`. -/
theorem HasWords32.at_idx {dm : Mem 32} {a : BitVec 32} {ws : List (BitVec 32)}
    (h : HasWords32 dm a ws) {k : Nat} (hk : k < ws.length) :
    HasWord32 dm (a + BitVec.ofNat 32 (4 * k)) ws[k] :=
  h k hk

/-- Extract a 16-bit halfword from a 32-bit separation cell (`lo` at `a`, `hi` at `a + 2`). -/
theorem hasHalf16_lo_of_sep {dm : Mem 32} {a w : BitVec 32} {R : Mem 32 → Prop}
    (h : dm =⋆ Eq ((UInt32.ofBitVec w).At a) ⋆ R) :
    HasHalf16 dm a (w.extractLsb' 0 16) := by
  rw [u32_At_eq_u16_sep (UInt32.ofBitVec w) a] at h
  exact hasHalf16_of_sep (R := Eq ((UInt16.ofBitVec (w.extractLsb' 16 16)).At (a + 2#32)) ⋆ R)
    (by ecancel)

theorem hasHalf16_hi_of_sep {dm : Mem 32} {a w : BitVec 32} {R : Mem 32 → Prop}
    (h : dm =⋆ Eq ((UInt32.ofBitVec w).At a) ⋆ R) :
    HasHalf16 dm (a + 2#32) (w.extractLsb' 16 16) := by
  rw [u32_At_eq_u16_sep (UInt32.ofBitVec w) a] at h
  exact hasHalf16_of_sep (R := Eq ((UInt16.ofBitVec (w.extractLsb' 0 16)).At a) ⋆ R)
    (by ecancel)

/-- Storing a 32-bit word at aligned `b` preserves `HasWord32` at any distinct aligned `a ≠ b`. -/
theorem hasWord32_storeInt_of_ne_aligned {dm : Mem 32} {a b w v : BitVec 32}
    (hw : HasWord32 dm a w) (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) (hne : a ≠ b) :
    HasWord32 (Mem.storeInt dm b 4 v.toInt) a w := by
  unfold HasWord32 at hw ⊢
  rw [LeanQbe.T.mem_loadBytes_def] at hw ⊢
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def]
  have hget : ∀ i ∈ List.range 4,
      (dm.union ((Int.toBytes 4 v.toInt).At b)).get? (a + BitVec.ofNat 32 i) =
        dm.get? (a + BitVec.ofNat 32 i) := by
    intro i hi
    rw [List.mem_range] at hi
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    have hnot : ¬ (a + BitVec.ofNat 32 i) ∈ ((Int.toBytes 4 v.toInt).At b) := by
      intro hmem
      rcases (mem_At_iff _ b _).mp hmem with ⟨j, hj, heq⟩
      rw [Int.toBytes_length] at hj
      have hnat := congrArg BitVec.toNat heq
      have haLt := a.isLt
      have hbLt := b.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      exact hne (BitVec.eq_of_toNat_eq (by omega))
    rw [Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or]
  rw [List.map_congr_left hget]
  exact hw

/-- Aliasing-safe 32-bit word load from `HasWord32`. -/
theorem load_all_u32_hasWord32 {d : MachineData 32} {addr w : BitVec 32}
    {ret : BitVec 32 → MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hw : HasWord32 d.dmem addr w) (hal : isAligned .W32 addr = true) :
    (MachineData.load d addr .W32 ret).All post = (ret w d).All post := by
  have hli : d.dmem.loadInt addr 4 = some (Int.ofBytes (UInt32.ofBitVec w).toBytes) := by
    rw [LeanQbe.T.mem_loadInt_def, hw]
    rfl
  unfold MachineData.load
  dsimp only [MemWidth.bytes, MemWidth.bits]
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Kraken.Effects.All_require_read_access, hli, bitvec32_ofInt_ofBytes_u32]

/-- Aliasing-safe 16-bit halfword load from `HasHalf16`. -/
theorem load_all_u16_hasHalf16 {d : MachineData 32} {addr : BitVec 32} {h16 : BitVec 16}
    {ret : BitVec 16 → MachineData 32 → Effects 32} {post : MachineState 32 → Prop}
    (hw : HasHalf16 d.dmem addr h16) (hal : isAligned .W16 addr = true) :
    (MachineData.load d addr .W16 ret).All post = (ret h16 d).All post := by
  have hli : d.dmem.loadInt addr 2 = some (Int.ofBytes (UInt16.ofBitVec h16).toBytes) := by
    rw [LeanQbe.T.mem_loadInt_def, hw]
    rfl
  unfold MachineData.load
  dsimp only [MemWidth.bytes, MemWidth.bits]
  simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Kraken.Effects.All_require_read_access, hli, bitvec16_ofInt_ofBytes_u16]

/-! ## 2. `C0Reach` Symbolic Reachability & Stepping Rules on `c0TextBytes` -/

/-- Symbolic `CTByteSem` (`CtProfile.bao1x`) reachability on `c0TextBytes`: starting from `ms₀`
with any prefix trace `k₀`, reaches `ms₁` with exact leakage `k₀ ++ L`. -/
def C0Reach (ms₀ ms₁ : MachineState 32) (L : LeakTrace 32) : Prop :=
  ∀ k₀ : LeakTrace 32,
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0TextBytes 0#32)
      (fun st => st.ms = ms₁ ∧ st.leak = k₀ ++ L) ⟨ms₀, k₀⟩

theorem C0Reach.refl (ms : MachineState 32) : C0Reach ms ms [] :=
  fun k₀ => .done _ ⟨rfl, by simp⟩

theorem C0Reach.trans {ms₀ ms₁ ms₂ : MachineState 32} {L₁ L₂ : LeakTrace 32}
    (h₁ : C0Reach ms₀ ms₁ L₁) (h₂ : C0Reach ms₁ ms₂ L₂) :
    C0Reach ms₀ ms₂ (L₁ ++ L₂) :=
  fun k₀ =>
    eventually_trans _ _ _ _ (h₁ k₀) fun st ⟨hms, hlk⟩ => by
      rcases st with ⟨ms, lk⟩
      dsimp only at hms hlk
      subst hms hlk
      simpa [List.append_assoc] using h₂ (k₀ ++ L₁)

/-- Nat-indexed deterministic loop induction over `C0Reach`. -/
theorem C0Reach.loop_nat {n : Nat} {S : Nat → MachineState 32} {stepL : Nat → LeakTrace 32}
    (hstep : ∀ i < n, C0Reach (S i) (S (i + 1)) (stepL i)) :
    C0Reach (S 0) (S n) ((List.range n).flatMap stepL) := by
  induction n with
  | zero => exact C0Reach.refl (S 0)
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)).trans (hstep m (Nat.lt_succ_self m))

/-- Lift any `C0Reach` with `C0PurePc` fetch PCs directly to `CoreIoExec 0`. -/
theorem C0Reach.toCoreIoExec {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ ks₁ : MachineState 32} {L : LeakTrace 32}
    (hrel₀ : BioKrakenRelScratch 0 c0TextBytes 0#32 core₀ sh₀ ks₀)
    (hloc₀ : BioLocalSramDom ks₀.data.dmem)
    (hr : C0Reach ks₀ ks₁ L)
    (hpure : ∀ pc ∈ fetchPcsOfLeak L, C0PurePc pc) :
    ∃ core' sh',
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec 0 core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 0 c0TextBytes 0#32 core' sh' ks₁ ∧
      (∀ a : BitVec 32, a ∈ ks₁.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0TextBytes 0#32)
      (fun st => st.ms.pc = ks₁.pc ∧ st.ms = ks₁ ∧ st.leak = [] ++ L) ⟨ks₀, []⟩ :=
    eventually_trans _ _ _ _ (hr []) fun st ⟨hms, hlk⟩ => .done st ⟨hms ▸ rfl, hms, hlk⟩
  obtain ⟨core', sh', ks', hExec, hrel', _, hEq, hdom', hoff'⟩ :=
    coreIoExec_of_c0_pure_ev (P := (· = ks₁)) (k₀ := []) hrel₀ hloc₀ hev hpure
  subst hEq
  exact ⟨core', sh', hExec, hrel', hdom', hoff'⟩

/-- Single-instruction `fetchDecode` from O(N) `checkPureBlockHws`. -/
theorem c0_fetchDecode_of_hws {i sz : Nat} {ins : Instr}
    (hi : i ≤ c0TextHws.length)
    (hchk : checkPureBlockHws (c0TextHws.drop i) [(sz, ins)] = true) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (2 * i)) = some (sz, ins) := by
  have hbl := checkStraightLineBlock_of_hws hi hchk
  unfold checkStraightLineBlock at hbl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbl
  exact hbl.1

theorem C0Reach.step_fetch {d : MachineData 32} {pc : Int64} {sz : Nat} {ins : Instr}
    {ms₁ : MachineState 32} {L : LeakTrace 32}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc = some (sz, ins))
    (hcont : ∀ k₀, execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d, pc⟩, k₀⟩ sz ins
      (fun st => st.ms = ms₁ ∧ st.leak = k₀ ++ L)) :
    C0Reach ⟨d, pc⟩ ms₁ L :=
  fun k₀ =>
    byteStepCT_fetch_step hfd
      (Kraken.RISCV.CT.effects_all_mono (fun _ h => .done _ h) _ (hcont k₀))

/-- Pure ALU register-update evaluator over `Kraken.RISCV.Operation`. -/
noncomputable def c0EvalAluOp (op : Operation) (regs : RegFile 32) : Option (RegFile 32) :=
  match op with
  | .LUI rd (.int64 imm) => some (regs.set rd ((imm.toBitVec.setWidth 32) <<< 12))
  | .ADDI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 + imm.toBitVec.setWidth 32))
  | .SLTIU rd rs1 (.int64 imm) =>
    some (regs.set rd (if (regs.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32))
  | .XORI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 ^^^ imm.toBitVec.setWidth 32))
  | .ORI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 ||| imm.toBitVec.setWidth 32))
  | .ANDI rd rs1 (.int64 imm) => some (regs.set rd (regs.get rs1 &&& imm.toBitVec.setWidth 32))
  | .SLLI rd rs1 sh => if sh < 32 then some (regs.set rd (regs.get rs1 <<< sh)) else none
  | .SRLI rd rs1 sh => if sh < 32 then some (regs.set rd ((regs.get rs1).ushiftRight sh)) else none
  | .SRAI rd rs1 sh => if sh < 32 then some (regs.set rd ((regs.get rs1).sshiftRight sh)) else none
  | .ADD rd rs1 rs2 => some (regs.set rd (regs.get rs1 + regs.get rs2))
  | .SUB rd rs1 rs2 => some (regs.set rd (regs.get rs1 - regs.get rs2))
  | .SLL rd rs1 rs2 => some (regs.set rd (regs.get rs1 <<< ((regs.get rs2).toNat % 32)))
  | .SLTU rd rs1 rs2 =>
    some (regs.set rd (if (regs.get rs1).ult (regs.get rs2) then 1#32 else 0#32))
  | .XOR rd rs1 rs2 => some (regs.set rd (regs.get rs1 ^^^ regs.get rs2))
  | .SRL rd rs1 rs2 =>
    some (regs.set rd ((regs.get rs1).ushiftRight ((regs.get rs2).toNat % 32)))
  | .SRA rd rs1 rs2 =>
    some (regs.set rd ((regs.get rs1).sshiftRight ((regs.get rs2).toNat % 32)))
  | .OR rd rs1 rs2 => some (regs.set rd (regs.get rs1 ||| regs.get rs2))
  | .AND rd rs1 rs2 => some (regs.set rd (regs.get rs1 &&& regs.get rs2))
  | .MUL rd rs1 rs2 => some (regs.set rd (regs.get rs1 * regs.get rs2))
  | .MULH rd rs1 rs2 => some (regs.set rd (rvMulh (regs.get rs1) (regs.get rs2)))
  | .MULHSU rd rs1 rs2 => some (regs.set rd (rvMulhsu (regs.get rs1) (regs.get rs2)))
  | .MULHU rd rs1 rs2 => some (regs.set rd (rvMulhu (regs.get rs1) (regs.get rs2)))
  | _ => none

noncomputable def c0EvalAluList : List (Nat × Operation) → RegFile 32 → Option (RegFile 32)
  | [], regs => some regs
  | (_, op) :: rest, regs =>
    match c0EvalAluOp op regs with
    | some regs' => c0EvalAluList rest regs'
    | none => none

noncomputable def c0AluListLeak (pc : Int64) : List (Nat × Operation) → LeakTrace 32
  | [] => []
  | (sz, _) :: rest =>
    let nextPc :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    .fetch (pc.toBitVec.setWidth 32) sz :: c0AluListLeak nextPc rest

noncomputable def c0AluListEndPc (pc : Int64) : List (Nat × Operation) → Int64
  | [] => pc
  | (sz, _) :: rest =>
    let nextPc :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    c0AluListEndPc nextPc rest

private theorem bv32_setWidth_zeroExtend (v : BitVec 32) :
    (v.zeroExtend 64).setWidth 32 = v := by wnf_omega

private theorem bv32_signExtend_self (v : BitVec 32) :
    v.signExtend 32 = v := by wnf_omega

theorem int64_nextPc_eq (n sz : Nat) (h : n + sz < 2 ^ 32) :
    Int64.ofBitVec
      (((Int64.ofNat n).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofNat (n + sz) := by
  change Int64.ofBitVec _ = Int64.ofBitVec (BitVec.ofNat 64 (n + sz))
  apply congrArg Int64.ofBitVec
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.ofNat, Int64.toBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem int64_jalr_even (v : BitVec 32) (hev : v.toNat % 2 = 0) :
    Int64.ofBitVec (((v + 0#32) &&& ~~~1#32).zeroExtend 64) = Int64.ofBitVec (v.zeroExtend 64) := by
  congr 1
  wnf_omega

theorem C0Reach.step_alu {d : MachineData 32} {pc : Int64} {sz : Nat} {op : Operation}
    {regs' : RegFile 32}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc = some (sz, ⟨op⟩))
    (heval : c0EvalAluOp op d.regs = some regs') :
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨{ d with regs := regs' }, nextPc⟩
      [.fetch (pc.toBitVec.setWidth 32) sz] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  cases op with
  | LUI rd imm | ADDI rd _ imm | SLTIU rd _ imm | XORI rd _ imm | ORI rd _ imm | ANDI rd _ imm =>
    cases imm with
    | int64 v =>
      simp only [c0EvalAluOp, Option.some.injEq] at heval
      subst heval
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        Operation.leakEvents, Operation.ctClass, ConstExpr.interp!, MachineData.setReg,
        Config.rv32imc, Config.bits, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
      try rw [bv32_signExtend_self]
      exact ⟨rfl, rfl⟩
    | _ => simp [c0EvalAluOp] at heval
  | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
    simp only [c0EvalAluOp] at heval
    by_cases hsh : sh < 32
    · simp only [hsh, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
        Operation.leakEvents, Operation.ctClass, MachineData.setReg, Config.rv32imc,
        Config.bits, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
      simp only [hsh, decide_true, Kraken.Effects.All]
      exact ⟨trivial, trivial⟩
    · simp only [hsh, ↓reduceIte] at heval
      cases heval
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLTU rd rs1 rs2 | XOR rd rs1 rs2
  | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2 =>
    simp only [c0EvalAluOp, Option.some.injEq] at heval
    subst heval
    dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
      Operation.leakEvents, Operation.ctClass, MachineData.setReg, Config.rv32imc,
      Config.bits, Config.hasM, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
    exact ⟨rfl, rfl⟩
  | _ => simp [c0EvalAluOp] at heval

/-- Chain `C0Reach.step_alu` across a straight-line ALU block via O(N) `checkPureBlockHws`. -/
theorem C0Reach.step_aluList {d : MachineData 32} {i : Nat} {ops : List (Nat × Operation)}
    {regs' : RegFile 32}
    (hi : i ≤ c0TextHws.length)
    (hchk : checkPureBlockHws (c0TextHws.drop i) (ops.map fun p => (p.1, ⟨p.2⟩)) = true)
    (heval : c0EvalAluList ops d.regs = some regs') :
    C0Reach ⟨d, Int64.ofNat (2 * i)⟩
      ⟨{ d with regs := regs' }, c0AluListEndPc (Int64.ofNat (2 * i)) ops⟩
      (c0AluListLeak (Int64.ofNat (2 * i)) ops) := by
  have hbl := checkStraightLineBlock_of_hws hi hchk
  generalize hpc : Int64.ofNat (2 * i) = pc at hbl ⊢
  clear hi hchk hpc
  induction ops generalizing d pc with
  | nil =>
    simp only [c0EvalAluList, Option.some.injEq] at heval
    subst heval
    exact C0Reach.refl ⟨d, pc⟩
  | cons hd rest ih =>
    rcases hd with ⟨sz, op⟩
    simp only [List.map_cons, checkStraightLineBlock, Config.rv32imc, Config.bits, Xlen.bits,
      Bool.and_eq_true, decide_eq_true_eq] at hbl
    simp only [c0EvalAluList] at heval
    cases h1 : c0EvalAluOp op d.regs with
    | none =>
      rw [h1] at heval
      cases heval
    | some r1 =>
      rw [h1] at heval
      exact (C0Reach.step_alu hbl.1 h1).trans
        (ih (d := { d with regs := r1 }) (pc := _) heval hbl.2)

/-- 1-step aliasing-safe `LW` via `HasWord32`. -/
theorem C0Reach.step_lw {d : MachineData 32} {pc : Int64} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    {addr w : BitVec 32}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.LW rd { base := rs1, offset := .int64 imm }⟩))
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = addr)
    (hw : HasWord32 d.dmem addr w) (hal : addr.toNat % 4 = 0) :
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨{ d with regs := d.regs.set rd w }, nextPc⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .load addr .W32] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, MemExpr.eval, ConstExpr.interp!, Config.rv32imc,
    Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, MachineData.setReg, CtProfile.bao1x,
    Kraken.Effects.All]
  rw [haddr, load_all_u32_hasWord32 hw (isAligned_w32_of_mod4 hal)]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  rw [bv32_signExtend_self]
  exact ⟨rfl, rfl⟩

/-- 1-step aliasing-safe signed `LH` via `HasHalf16`. -/
theorem C0Reach.step_lh {d : MachineData 32} {pc : Int64} {sz : Nat} {rd rs1 : Reg} {imm : Int64}
    {addr : BitVec 32} {h16 : BitVec 16}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.LH rd { base := rs1, offset := .int64 imm }⟩))
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = addr)
    (hw : HasHalf16 d.dmem addr h16) (hal : addr.toNat % 2 = 0) :
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨{ d with regs := d.regs.set rd (h16.signExtend 32) }, nextPc⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .load addr .W16] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, MemExpr.eval, ConstExpr.interp!, Config.rv32imc,
    Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, MachineData.setReg, CtProfile.bao1x,
    Kraken.Effects.All]
  rw [haddr, load_all_u16_hasHalf16 hw (isAligned_w16_of_mod2 hal)]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  exact ⟨rfl, rfl⟩

/-- 1-step `SW` updating word `k` of a separation-memory word array `ws`. -/
theorem C0Reach.step_sw_words {d : MachineData 32} {pc : Int64} {sz : Nat}
    {rs2 rs1 : Reg} {imm : Int64} {ws : List (BitVec 32)} {a : BitVec 32} {k : Nat}
    {R : Mem 32 → Prop}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.SW rs2 { base := rs1, offset := .int64 imm }⟩))
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At a) ⋆ R)
    (hk : k < ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) (ha : a.toNat % 4 = 0)
    (haddr : d.regs.get rs1 + imm.toBitVec.setWidth 32 = a + BitVec.ofNat 32 (4 * k)) :
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    let v := d.regs.get rs2
    let dm' := Mem.storeInt d.dmem (a + BitVec.ofNat 32 (4 * k)) 4 v.toInt
    (dm' =⋆ Eq ((words32ToBytes (ws.set k v)).At a) ⋆ R) ∧
    C0Reach ⟨d, pc⟩ ⟨{ d with dmem := dm' }, nextPc⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .store (a + BitVec.ofNat 32 (4 * k)) .W32] := by
  have hmem' : d.dmem =⋆ Eq ((UInt32.ofBitVec (ws[k]'hk)).At (a + BitVec.ofNat 32 (4 * k))) ⋆
      ((Eq ((words32ToBytes (ws.take k)).At a) ⋆
        Eq ((words32ToBytes (ws.drop (k + 1))).At (a + BitVec.ofNat 32 (4 * (k + 1))))) ⋆ R) := by
    rw [words32At_split hk hfit] at hmem
    ecancel
  refine ⟨?_, C0Reach.step_fetch hfd fun k₀ => ?_⟩
  · have hst := storeInt_sep_u32 hmem' (d.regs.get rs2)
    have hst' : Mem.storeInt d.dmem (a + BitVec.ofNat 32 (4 * k)) 4 (d.regs.get rs2).toInt =⋆
        (Eq ((words32ToBytes (ws.take k)).At a) ⋆
         Eq ((UInt32.ofBitVec (d.regs.get rs2)).At (a + BitVec.ofNat 32 (4 * k))) ⋆
         Eq ((words32ToBytes (ws.drop (k + 1))).At (a + BitVec.ofNat 32 (4 * (k + 1))))) ⋆ R := by
      ecancel
    rwa [← words32At_set hk hfit] at hst'
  · dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
      Operation.leakEvents, Operation.ctClass, MemExpr.eval, ConstExpr.interp!, Config.rv32imc,
      Config.bits, Xlen.bits, MemWidth.bytes, MemWidth.bits, CtProfile.bao1x, Kraken.Effects.All]
    rw [haddr, store_sep32 d (a + BitVec.ofNat 32 (4 * k)) .W32 _ _ _ _ hmem'
      (UInt32.toBytes_length _) (isAligned_w32_add_const ha (by omega)),
      Kraken.Effects.All_require_write_access]
    dsimp only [Kraken.Effects.All, MemWidth.bytes]
    rw [BitVec.setWidth_eq]
    exact ⟨rfl, rfl⟩

/-- 1-step `JAL`. -/
theorem C0Reach.step_jal {d : MachineData 32} {pc : Int64} {sz : Nat} {rd : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc = some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (hal : ((pc + imm).toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc32 : BitVec 32 := (pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz
    let tgt : Int64 := Int64.ofBitVec (((pc + imm).toBitVec.setWidth 32).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨{ d with regs := d.regs.set rd nextPc32 }, tgt⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .jump] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    MachineData.setReg, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x,
    Kraken.Effects.All]
  simp only [hal, ↓reduceIte, Int64.toBitVec_ofBitVec, bv32_setWidth_zeroExtend,
    Kraken.Effects.All]
  exact ⟨trivial, trivial⟩

/-- 1-step `JALR`. -/
theorem C0Reach.step_jalr {d : MachineData 32} {pc : Int64} {sz : Nat} {rd rs1 : Reg}
    {imm : Int64}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.JALR rd rs1 (.int64 imm)⟩)) :
    let nextPc32 : BitVec 32 := (pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz
    let tgt32 : BitVec 32 := (d.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32
    C0Reach ⟨d, pc⟩
      ⟨{ d with regs := d.regs.set rd nextPc32 }, Int64.ofBitVec (tgt32.zeroExtend 64)⟩
      [.fetch (pc.toBitVec.setWidth 32) sz, .jalr tgt32] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  have hal : ((d.regs.get rs1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 := by
    wnf_omega
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, ConstExpr.interp!, MachineData.setReg,
    Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x, Kraken.Effects.All]
  simp only [Int64.toBitVec_ofBitVec, bv32_setWidth_zeroExtend, hal, ↓reduceIte,
    Kraken.Effects.All]
  exact ⟨trivial, trivial⟩

/-- 1-step `BNE`. -/
theorem C0Reach.step_bne {d : MachineData 32} {pc : Int64} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (hal : ((pc + imm).toBitVec.setWidth 32).toNat % 2 = 0) :
    let taken : Bool := d.regs.get rs1 != d.regs.get rs2
    let nextPc : Int64 :=
      if taken then Int64.ofBitVec (((pc + imm).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨d, nextPc⟩ [.fetch (pc.toBitVec.setWidth 32) sz, .branch taken] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x,
    Kraken.Effects.All]
  cases h : (d.regs.get rs1 != d.regs.get rs2)
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩
  · simp only [↓reduceIte, hal, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩

/-- 1-step `BEQ`. -/
theorem C0Reach.step_beq {d : MachineData 32} {pc : Int64} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (hal : ((pc + imm).toBitVec.setWidth 32).toNat % 2 = 0) :
    let taken : Bool := d.regs.get rs1 == d.regs.get rs2
    let nextPc : Int64 :=
      if taken then Int64.ofBitVec (((pc + imm).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨d, nextPc⟩ [.fetch (pc.toBitVec.setWidth 32) sz, .branch taken] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x,
    Kraken.Effects.All]
  cases h : (d.regs.get rs1 == d.regs.get rs2)
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩
  · simp only [↓reduceIte, hal, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩

/-- 1-step `BLT`. -/
theorem C0Reach.step_blt {d : MachineData 32} {pc : Int64} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.BLT rs1 rs2 (.int64 imm)⟩))
    (hal : ((pc + imm).toBitVec.setWidth 32).toNat % 2 = 0) :
    let taken : Bool := (d.regs.get rs1).slt (d.regs.get rs2)
    let nextPc : Int64 :=
      if taken then Int64.ofBitVec (((pc + imm).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨d, nextPc⟩ [.fetch (pc.toBitVec.setWidth 32) sz, .branch taken] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x,
    Kraken.Effects.All]
  cases h : (d.regs.get rs1).slt (d.regs.get rs2)
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩
  · simp only [↓reduceIte, hal, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩

/-- 1-step `BGE`. -/
theorem C0Reach.step_bge {d : MachineData 32} {pc : Int64} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hfd : fetchDecode Config.rv32imc c0TextBytes 0#32 pc =
      some (sz, ⟨.BGE rs1 rs2 (.int64 imm)⟩))
    (hal : ((pc + imm).toBitVec.setWidth 32).toNat % 2 = 0) :
    let taken : Bool := !((d.regs.get rs1).slt (d.regs.get rs2))
    let nextPc : Int64 :=
      if taken then Int64.ofBitVec (((pc + imm).toBitVec.setWidth 32).zeroExtend 64)
      else Int64.ofBitVec (((pc.toBitVec.setWidth 32) + BitVec.ofNat 32 sz).zeroExtend 64)
    C0Reach ⟨d, pc⟩ ⟨d, nextPc⟩ [.fetch (pc.toBitVec.setWidth 32) sz, .branch taken] := by
  refine C0Reach.step_fetch hfd fun k₀ => ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, CtProfile.bao1x,
    Kraken.Effects.All]
  cases h : !((d.regs.get rs1).slt (d.regs.get rs2))
  · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩
  · simp only [↓reduceIte, hal, Kraken.Effects.All]
    exact ⟨trivial, trivial⟩

/-- Batch checker for `∀ pc ∈ pcs, C0PurePc pc` via a single `by decide +kernel`. -/
theorem all_c0PurePc_of_check {pcs : List (BitVec 32)}
    (h : pcs.all (fun p => isPureC0Boundary 0 c0TextHws p.toNat) = true) :
    ∀ pc ∈ pcs, C0PurePc pc :=
  fun pc hmem => c0PurePc_of_check (List.all_eq_true.mp h pc hmem)

/-- One-step `CoreIoExec` for `ADDI rd .x16 0` (used at `0x3d8` and `0x428` in `fe_mul`). -/
theorem coreIoExec_addi_fifo0Pop {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : bioInstrNoGpio d = true)
    (hop : d.instr.op = .ADDI rd .x16 (.int64 0))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get 0).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v }
      { sh with fifos := sh.fifos.set 0 (sh.fifos.get 0).pop.2 }
      [.fifoPop 0 v] [c.pc] := by
  have hpeek : (sh.fifos.get 0).peek = v := by
    cases hf : sh.fifos.get 0 with
    | mk es lr =>
      simp only [hf] at hent
      simp [BioFifo.peek, hent]
  have hrd_r : (sh.fifos.get 0).readable = true := by simp [BioFifo.readable, hent]
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd v },
         { sh with fifos := sh.fifos.set 0 (sh.fifos.get 0).pop.2 }, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hNext : (Int64.ofBitVec (((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&&
        ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
        (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size &&& ~~~1#32 := by wnf_omega
    have hcw : ∀ sh', checkWriteBlock sh' e rd = none := fun sh' => by
      cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hdw : ∀ sh' w, applyDeviceWrite c sh' rd w = ({ c with regs := c.regs.set rd w }, sh') :=
      fun sh' w => by cases rd <;> first | rfl | exact absurd hrd16 (by decide)
    have hOpRd : opArchRd (.ADDI rd .x16 (.int64 0)) = some rd := by
      unfold opArchRd bioDestReg
      dsimp only
      cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hrb : checkArchReadBlock c sh (.ADDI rd .x16 (.int64 0)) = none := by
      unfold checkArchReadBlock firstEmptyFifo archFifoRdMask archEventRd opSrcRegs fifoMaskOfReg
      simp [hrd_r, show (Reg.x16 == Reg.x30) = false from rfl]
    have hpop : popMaskedFifos sh (archFifoRdMask (.ADDI rd .x16 (.int64 0))) =
        { sh with fifos := sh.fifos.set 0 (sh.fifos.get 0).pop.2 } := by
      cases sh with
      | mk fifos _ _ _ _ _ _ _ =>
        cases fifos
        simp [popMaskedFifos, archFifoRdMask, opSrcRegs, fifoMaskOfReg, Vec4.get, Vec4.set]
    have heval : (archEvalRegs cid c sh e (.ADDI rd .x16 (.int64 0))).get .x16 = v := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide), RegFile.get_set_same _ (by decide)]
      exact hpeek
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, hpop, hOpRd]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      MachineData.setReg, Config.bits, Xlen.bits, Config.rv32imc, Option.map, isFenceOp]
    rw [heval, show BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 from rfl, BitVec.add_zero,
      RegFile.get_set_same _ hrd0, hcw, hdw, hNext]
    rfl
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_bioInstr hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
