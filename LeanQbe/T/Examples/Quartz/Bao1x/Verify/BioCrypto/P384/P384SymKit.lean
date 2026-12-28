/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.StaticCertsP384
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384DerSec1Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import Kraken.RISCV.MmioSem
public import Kraken.RISCV.OmniSemantics
public import Kraken.RISCV.CTByteSem

/-!
# RV32IMAC Safe Multi-Step Semantics & Symbolic State Kit for BaoWeb P-384 (`P384SymKit`)

Strictly `<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`:
1. **`p384PcSafe` & `P384SafeSteps`**: Inductive multi-step execution directly over
   `Kraken.RISCV.byteStep1 .rv32imacM p384Bytes P384_BASE` proving at every step that PC lies
   strictly inside `[P384_BASE, PC_PANIC_FMT)` and `≠ PC_RUST_BEGIN_UNWIND` (panic-freedom!).
2. **Bridges**: `P384SafeSteps.deterministic`, `P384SafeSteps.trans`, `P384SafeSteps.to_eventually`,
   `P384SafeSteps.to_mmioSteps` (zero MMIO events for ANY `MmioEnv 32`), and
   `P384SafeSteps.no_panic`.
3. **Trace Checker & Separation Regions (`p384CheckTrace`, `P384Region`, `P384Mem`,
   `P384RodataSep`, `P384SymState`)**: Reuses `Boot0.RVal` and `Boot0.CryptoRegsV2`, keeps
   `.rodata` automatically `⋆`-separated for direct constant reads, and defines `p384SymAlu`,
   `p384SymMem`, `p384SymOp`, and `p384SymTrace`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. Safe Multi-Step Relation (`P384SafeSteps`) & Bridges -/

/-- Panic-free code-address invariant: PC lies strictly inside executable `.text` prior to
`panic_fmt` (`0x6009_1088`) / `slice_index_fail` (`0x6009_1098`) and never hits
`rust_begin_unwind` (`0x6009_0012`). -/
def p384PcSafe (pc : BitVec 32) : Prop :=
  P384_BASE.toNat ≤ pc.toNat ∧ pc.toNat < PC_PANIC_FMT.toNat ∧ pc ≠ PC_RUST_BEGIN_UNWIND

instance (pc : BitVec 32) : Decidable (p384PcSafe pc) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Project 32-bit PC from `Int64`. -/
abbrev p384Pc32 (pc : Int64) : BitVec 32 := pc.toBitVec.setWidth 32

theorem p384Pc32_p384Pc64 (a : BitVec 32) : p384Pc32 (p384Pc64 a) = a := by
  unfold p384Pc32 p384Pc64
  rw [Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)), Nat.mod_eq_of_lt a.isLt]

theorem p384Pc64_toNat_eq (a : BitVec 32) : (p384Pc64 a).toUInt64.toNat = a.toNat := by
  unfold p384Pc64
  change (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.toNat = a.toNat
  rw [Int64.toBitVec_ofBitVec]
  change (a.setWidth 64).toNat = a.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

theorem p384Pc64_add_of_lt {a : BitVec 32} {n : Nat} (h : a.toNat + n < 2 ^ 32) :
    p384Pc64 a + Int64.ofNat n = p384Pc64 (a + BitVec.ofNat 32 n) := by
  have hN : n < 2 ^ 32 := by omega
  unfold p384Pc64
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  have hOf : (Int64.ofNat n).toBitVec.toNat = n := by
    have : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hN (by decide))]
  rw [BitVec.toNat_add, hOf]
  change ((a.setWidth 64).toNat + n) % 2 ^ 64 = ((a + BitVec.ofNat 32 n).setWidth 64).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)), Nat.mod_eq_of_lt hN,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

theorem p384Pc64_add_imm {cpc : BitVec 32} (imm : Int64)
    (hNoOv : 0 ≤ (cpc.toNat : Int) + imm.toInt ∧ (cpc.toNat : Int) + imm.toInt < 2 ^ 32) :
    p384Pc64 cpc + imm = p384Pc64 (cpc + imm.toBitVec.setWidth 32) := by
  unfold p384Pc64
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec]
  have hExt : ∀ x : BitVec 32, (x.zeroExtend 64).toInt = (x.toNat : Int) := fun x => by
    have hNat : (x.zeroExtend 64).toNat = x.toNat := by
      change (x.setWidth 64).toNat = x.toNat
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
    have hlt : 2 * (x.zeroExtend 64).toNat < 2 ^ 64 := by
      rw [hNat]; have := x.isLt; omega
    rw [BitVec.toInt_eq_toNat_of_lt hlt, hNat]
  have hMod : ((cpc.toNat : Int) + imm.toInt) % ((2 ^ 32 : Nat) : Int) =
      ((cpc + imm.toBitVec.setWidth 32).toNat : Int) := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth]
    have hImmMod : ((imm.toBitVec.toNat % 2 ^ 32 : Nat) : Int) =
        imm.toInt % ((2 ^ 32 : Nat) : Int) := by
      change ((imm.toBitVec.toNat % 2 ^ 32 : Nat) : Int) =
        imm.toBitVec.toInt % ((2 ^ 32 : Nat) : Int)
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · rw [Int.natCast_emod]
      · have h264 : ((2 ^ 64 : Nat) : Int) = ((2 ^ 32 : Nat) : Int) * ((2 ^ 32 : Nat) : Int) := by
          decide
        rw [h264, Int.sub_mul_emod_self_left, Int.natCast_emod]
    rw [Int.add_emod, ← hImmMod, Int.natCast_emod, ← Int.add_emod, ← Int.natCast_add,
      ← Int.natCast_emod]
    exact congrArg Nat.cast (by rw [Nat.add_mod_mod])
  have hVal : (cpc.toNat : Int) + imm.toInt = ((cpc + imm.toBitVec.setWidth 32).toNat : Int) := by
    rw [← hMod, Int.emod_eq_of_lt hNoOv.1 (by exact_mod_cast hNoOv.2)]
  apply BitVec.eq_of_toInt_eq
  have hAddInt : (cpc.zeroExtend 64 + imm.toBitVec).toInt =
      ((cpc.zeroExtend 64).toInt + imm.toBitVec.toInt).bmod (2 ^ 64) :=
    BitVec.toInt_add _ _
  rw [hAddInt, hExt cpc, hExt (cpc + imm.toBitVec.setWidth 32)]
  change ((cpc.toNat : Int) + imm.toInt).bmod (2 ^ 64) = _
  rw [Int.bmod_eq_of_le (by omega) (by omega), hVal]

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Panic-free `n`-step RV32IMAC execution directly over
`Kraken.RISCV.byteStep1 .rv32imacM img P384_BASE`. Every executed state has canonical
zero-extended 32-bit PC inside `[P384_BASE, PC_PANIC_FMT) \ {PC_RUST_BEGIN_UNWIND}`. -/
inductive P384SafeStepsGen (img : ByteArray) :
    Nat → MachineState 32 → MachineState 32 → Prop where
  | refl (s : MachineState 32) : P384SafeStepsGen img 0 s s
  | step {n : Nat} {s0 s1 s2 : MachineState 32} {pc : BitVec 32}
      (hPc : s0.pc = p384Pc64 pc)
      (hSafe : p384PcSafe pc)
      (h1 : byteStep1 .rv32imacM img P384_BASE s0 (fun s => s = s1))
      (hRest : P384SafeStepsGen img n s1 s2) :
      P384SafeStepsGen img (n + 1) s0 s2

abbrev P384SafeSteps : Nat → MachineState 32 → MachineState 32 → Prop :=
  P384SafeStepsGen p384Bytes

theorem P384SafeStepsGen.trans {img : ByteArray} {n m : Nat} {s0 s1 s2 : MachineState 32}
    (h1 : P384SafeStepsGen img n s0 s1) (h2 : P384SafeStepsGen img m s1 s2) :
    P384SafeStepsGen img (n + m) s0 s2 := by
  induction h1 with
  | refl _ => simpa using h2
  | step hPc hs hStep _ ih =>
    rw [Nat.add_right_comm]
    exact .step hPc hs hStep (ih h2)

private theorem all_det_unique {w : Nat} {eff : Effects w} {s1 s2 : MachineState w}
    (hDet : eff.deterministic = true)
    (h1 : eff.All (fun s => s = s1)) (h2 : eff.All (fun s => s = s2)) : s1 = s2 := by
  induction eff with
  | done a => exact h1.symm.trans h2
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => cases h1
  | undefined _ _ => cases hDet
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hDet h1 h2

theorem byteStep1_det_eq {img : ByteArray} {s0 s1 s2 : MachineState 32}
    (h1 : byteStep1 .rv32imacM img P384_BASE s0 (fun s => s = s1))
    (h2 : byteStep1 .rv32imacM img P384_BASE s0 (fun s => s = s2)) : s1 = s2 :=
  all_det_unique (CT.stepB_deterministic .rv32imacM img P384_BASE s0) h1 h2

theorem P384SafeStepsGen.deterministic {img : ByteArray} :
    ∀ {n : Nat} {s0 s1 s2 : MachineState 32},
      P384SafeStepsGen img n s0 s1 → P384SafeStepsGen img n s0 s2 → s1 = s2
  | 0, _, _, _, .refl _, .refl _ => rfl
  | _ + 1, _, _, _, .step _ _ h1 r1, .step _ _ h2 r2 => by
    have heq := byteStep1_det_eq h1 h2
    subst heq
    exact P384SafeStepsGen.deterministic r1 r2

theorem P384SafeStepsGen.to_eventually {img : ByteArray} {n : Nat} {s0 s1 : MachineState 32}
    (h : P384SafeStepsGen img n s0 s1) :
    Eventually (byteStep1 .rv32imacM img P384_BASE) (fun s => s = s1) s0 := by
  induction h with
  | refl s => exact .done s rfl
  | step _ _ h1 _ ih =>
    exact .step _ (fun s => s = _) h1 (fun s hs => by subst hs; exact ih)

/-- Panic-freedom invariant: no intermediate step along a `P384SafeSteps` trace ever enters
`rust_begin_unwind`, `panic_fmt`, or `slice_index_fail`. -/
theorem P384SafeStepsGen.no_panic {img : ByteArray} {n : Nat} {s0 sN : MachineState 32}
    (h : P384SafeStepsGen img n s0 sN) :
    ∀ j < n, ∀ sj, P384SafeStepsGen img j s0 sj →
      p384PcSafe (p384Pc32 sj.pc) ∧
      p384Pc32 sj.pc ≠ PC_RUST_BEGIN_UNWIND ∧
      p384Pc32 sj.pc ≠ PC_PANIC_FMT ∧
      p384Pc32 sj.pc ≠ PC_SLICE_INDEX_FAIL := by
  induction h with
  | refl _ => intro j hj; omega
  | @step m s0 s1 s2 pc hPc hSafe hStep _ ih =>
    intro j hj sj hSj
    cases j with
    | zero =>
      cases hSj
      rw [hPc, p384Pc32_p384Pc64]
      refine ⟨hSafe, hSafe.2.2, ?_, ?_⟩
      · intro hEq; rw [hEq] at hSafe; exact Nat.lt_irrefl _ hSafe.2.1
      · intro hEq; rw [hEq] at hSafe; exact absurd hSafe.2.1 (by decide)
    | succ k =>
      cases hSj with
      | step _ _ h1' hR' =>
        have heq := byteStep1_det_eq hStep h1'
        subst heq
        exact ih k (Nat.lt_of_succ_lt_succ hj) sj hR'

/-- Lift any `P384SafeSteps` trace to `MmioByteSteps .rv32imacM` for ANY `MmioEnv 32` whose
`extMip` matches `csrs.mip` (emitting strictly ZERO MMIO events!). -/
theorem P384SafeStepsGen.to_mmioSteps {img : ByteArray} (hSz : img.size = p384ImgSize)
    (env : MmioEnv 32) {n : Nat} {s0 s1 : MachineState 32}
    (hMip : ∀ j < n, ∀ sj, P384SafeStepsGen img j s0 sj → ∀ t, env.extMip t = sj.data.csrs.mip)
    (h : P384SafeStepsGen img n s0 s1) :
    ∀ log tick,
      MmioByteSteps .rv32imacM img P384_BASE env n ⟨s0, log, tick⟩ ⟨s1, log, tick + n⟩ := by
  induction h with
  | refl s =>
    intro log tick
    simpa using MmioByteSteps.refl (cfg := .rv32imacM) (img := img) (baseAddr := P384_BASE)
      (env := env) ⟨s, log, tick⟩
  | @step m s0 s1 s2 pc hPc hSafe hStep _ ih =>
    intro log tick
    have hIn : pcInImage P384_BASE img.size s0.pc := by
      unfold pcInImage
      rw [hPc, p384Pc64_toNat_eq, hSz]
      have hNoWrap : P384_BASE.toNat + p384ImgSize ≤ 2 ^ 32 := by decide
      have hLtImg : PC_PANIC_FMT.toNat ≤ P384_BASE.toNat + p384ImgSize := by decide
      exact ⟨hNoWrap, hSafe.1, Nat.lt_of_lt_of_le hSafe.2.1 hLtImg⟩
    have hMip0 : env.extMip tick = s0.data.csrs.mip :=
      hMip 0 (Nat.zero_lt_succ m) s0 (.refl s0) tick
    have hStIn : (⟨{ s0.data with csrs := { s0.data.csrs with mip := env.extMip tick } },
        s0.pc⟩ : MachineState 32) = s0 := by
      cases s0 with | mk d p =>
        cases d with | mk r dm cs =>
          cases cs
          simp only [hMip0]
    have hDet := CT.stepB_deterministic .rv32imacM img P384_BASE s0
    obtain ⟨ks', hEv, hEq⟩ := evalEffectsMmio_of_all Config.rv32imacM.priv env s0 tick log
      (unalignedCauseOfStep .rv32imacM img P384_BASE s0.pc) hStep hDet
    subst hEq
    have hMmio1 : MmioByteStep .rv32imacM img P384_BASE env
        ⟨s0, log, tick⟩ ⟨ks', log, tick + 1⟩ := by
      unfold MmioByteStep
      refine ⟨hIn, ?_⟩
      dsimp only
      rw [hStIn]
      have hEv' : evalEffectsMmio PrivMode.M env s0 tick log
          (stepB .rv32imacM img P384_BASE s0 .done)
          (unalignedCauseOfStep .rv32imacM img P384_BASE s0.pc) = some (ks', log) := hEv
      rw [hEv']
    have hMipRest : ∀ j < m, ∀ sj, P384SafeStepsGen img j ks' sj →
        ∀ t, env.extMip t = sj.data.csrs.mip :=
      fun j hj sj hSj t => hMip (j + 1) (Nat.succ_lt_succ hj) sj (.step hPc hSafe hStep hSj) t
    have hRestM := ih hMipRest log (tick + 1)
    rw [show tick + (m + 1) = (tick + 1) + m by omega]
    exact .step hMmio1 hRestM

private theorem stepB_of_fetchDecode_gen (cfg : Config) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) {st : MachineState cfg.bits} {sz : Nat} {ins : Instr}
    (hK : fetchDecode cfg img baseAddr st.pc = some (sz, ins)) :
    stepB cfg img baseAddr st .done = execDecoded cfg st sz ins .done := by
  unfold fetchDecode at hK
  unfold stepB
  dsimp only at hK ⊢
  split at hK
  · rename_i hIn; simp only [hIn, ↓reduceIte]
    split at hK
    · rename_i hAl; simp only [hAl, ↓reduceIte]
      split at hK
      · rename_i h2; simp only [h2, ↓reduceIte]
        split at hK
        · rename_i h32; simp only [h32, ↓reduceIte]
          split at hK
          · rename_i h4; simp only [h4, ↓reduceIte]
            split at hK
            · cases hK
            · rename_i i _
              injection hK with hp; injection hp with hsz hi; subst hsz; subst hi
              rfl
          · cases hK
        · rename_i h16; simp only [h16]
          split at hK
          · rename_i hC; simp only [hC, ↓reduceIte]
            cases hd : decode16 cfg.xlen
                (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hd] at hK; cases hK
            | some i =>
              rw [hd] at hK; injection hK with hp; injection hp with hsz hi; subst hsz; subst hi
              rfl
          · cases hK
      · cases hK
    · cases hK
  · cases hK

theorem stepB_of_p384FetchDecode {pc : BitVec 32} {sz : Nat} {ins : Instr}
    (hDec : p384FetchDecode pc = some (sz, ins)) (d : MachineData 32) :
    stepB .rv32imacM p384Bytes P384_BASE ⟨d, p384Pc64 pc⟩ .done =
      execDecoded .rv32imacM ⟨d, p384Pc64 pc⟩ sz ins .done :=
  stepB_of_fetchDecode_gen .rv32imacM p384Bytes P384_BASE (p384FetchDecode_sound hDec)

/-! ## 2. Trace Checker & Memory Separation Regions (`P384Region`, `P384Mem`) -/

/-- Decidable O(3) kernel trace checker verifying both `p384PcSafe` and exact RV32IMAC decode for
every instruction in a straight-line trace. -/
def p384CheckTrace : List (BitVec 32 × Nat × Operation) → Prop
  | [] => True
  | (pc, sz, op) :: rest =>
    p384PcSafe pc ∧ p384FetchDecode pc = some (sz, ⟨op⟩) ∧ p384CheckTrace rest

instance instDecidableP384CheckTrace : ∀ tr, Decidable (p384CheckTrace tr)
  | [] => isTrue trivial
  | (pc, sz, op) :: rest =>
    haveI := instDecidableP384CheckTrace rest
    inferInstanceAs (Decidable (p384PcSafe pc ∧ p384FetchDecode pc = some (sz, ⟨op⟩) ∧
      p384CheckTrace rest))

/-- Memory region tracked by `P384Mem`. -/
inductive P384Region where
  | empty
  | word (base : BitVec 32) (nWords : Nat) (words : Nat → BitVec 32)
  | byte (base : BitVec 32) (nBytes : Nat) (bytes : Nat → UInt8)

def P384Region.base : P384Region → BitVec 32
  | .empty => 0#32
  | .word b _ _ | .byte b _ _ => b

def P384Region.toBytes : P384Region → List UInt8
  | .empty => []
  | .word _ n words => (List.range n).flatMap (fun i => Int.toBytes 4 (words i).toInt)
  | .byte _ n bytes => (List.range n).map bytes

def P384Region.asSep : P384Region → (Mem 32 → Prop)
  | .empty => Std.ExtHashMap.emp
  | r => Eq (r.toBytes.At r.base)

def P384Region.Valid : P384Region → Prop
  | .empty => True
  | .word b n _ => b.toNat % 4 = 0 ∧ b.toNat + 4 * n ≤ 2 ^ 32
  | .byte b n _ => b.toNat + n ≤ 2 ^ 32

/-- Exact read-only `.rodata` 32-bit word table (`187` 4-byte words = `748` B at `0x6009_10a8`). -/
def p384RodataWord (i : Nat) : BitVec 32 :=
  p384U32At (p384TextSize + 4 * i)

def P384RodataSep : Mem 32 → Prop :=
  (P384Region.word P384_RODATA_BASE (p384RodataSize / 4) p384RodataWord).asSep

/-- 6-region symbolic memory layout (with optional separated read-only `P384RodataSep`). -/
structure P384Mem where
  r0 : P384Region
  r1 : P384Region
  r2 : P384Region
  r3 : P384Region
  r4 : P384Region
  r5 : P384Region
  hasRodata : Bool := false

def P384Mem.empty : P384Mem := ⟨.empty, .empty, .empty, .empty, .empty, .empty, false⟩

def P384Mem.roSep (m : P384Mem) : Mem 32 → Prop :=
  if m.hasRodata then P384RodataSep else Std.ExtHashMap.emp

def P384Mem.get (m : P384Mem) : Nat → Option P384Region
  | 0 => some m.r0 | 1 => some m.r1 | 2 => some m.r2
  | 3 => some m.r3 | 4 => some m.r4 | 5 => some m.r5
  | _ => none

def P384Mem.baseOf (m : P384Mem) : Nat → BitVec 32
  | 0 => m.r0.base | 1 => m.r1.base | 2 => m.r2.base
  | 3 => m.r3.base | 4 => m.r4.base | 5 => m.r5.base
  | _ => 0#32

def P384Mem.set (m : P384Mem) (tag : Nat) (r : P384Region) : P384Mem :=
  match tag with
  | 0 => { m with r0 := r } | 1 => { m with r1 := r } | 2 => { m with r2 := r }
  | 3 => { m with r3 := r } | 4 => { m with r4 := r } | 5 => { m with r5 := r }
  | _ => m

def P384Mem.asSep (m : P384Mem) : Mem 32 → Prop :=
  m.r0.asSep ⋆ (m.r1.asSep ⋆ (m.r2.asSep ⋆ (m.r3.asSep ⋆ (m.r4.asSep ⋆ (m.r5.asSep ⋆ m.roSep)))))

def P384Mem.Matches (m : P384Mem) (frame : Mem 32 → Prop) (dmem : Mem 32) : Prop :=
  m.r0.Valid ∧ m.r1.Valid ∧ m.r2.Valid ∧ m.r3.Valid ∧ m.r4.Valid ∧ m.r5.Valid ∧
  (dmem =⋆ m.asSep ⋆ frame)

def p384RValValid (m : P384Mem) : RVal → Prop
  | .val _ => True
  | .ptr tag base _ => base = m.baseOf tag

def p384RegsAgree (m : P384Mem) (cr : CryptoRegsV2) (rf : RegFile 32) : Prop :=
  ∀ r : Reg, rf.get r = (cr.get r).eval ∧ p384RValValid m (cr.get r)

theorem p384RegsAgree_ofRegFile (m : P384Mem) (rf : RegFile 32) :
    p384RegsAgree m (CryptoRegsV2.ofRegFile rf) rf := by
  intro r; cases r <;> exact ⟨rfl, trivial⟩

theorem p384RegsAgree_set {m : P384Mem} {cr : CryptoRegsV2} {rf : RegFile 32}
    (hA : p384RegsAgree m cr rf) (r : Reg) (v : RVal) (hV : p384RValValid m v) :
    p384RegsAgree m (cr.set r v) (rf.set r v.eval) := by
  intro r'
  rw [CryptoRegsV2.get_set, RegFile.get_set]
  split
  · exact ⟨rfl, hV⟩
  · exact hA r'

/-- Symbolic execution state for `p384_verify` straight-line blocks. -/
structure P384SymState where
  pc : BitVec 32
  regs : CryptoRegsV2
  mem : P384Mem

def P384SymState.Matches (cs : P384SymState) (frame : Mem 32 → Prop)
    (st : MachineState 32) : Prop :=
  st.pc = p384Pc64 cs.pc ∧ p384RegsAgree cs.mem cs.regs st.data.regs ∧
  cs.mem.Matches frame st.data.dmem

/-! ## 3. Symbolic Stepper (`p384SymAlu`, `p384SymMem`, `p384SymTrace`) -/

def p384SymAlu (sz : Nat) (op : Operation) (cs : P384SymState) : Option P384SymState :=
  match cs with
  | ⟨cpc, regs, mem⟩ =>
    let npc := cpc + BitVec.ofNat 32 sz
    let setVal (rd : Reg) (v : BitVec 32) := some ⟨npc, regs.set rd (.val v), mem⟩
    match op with
    | .LUI rd (.int64 imm) => setVal rd ((imm.toBitVec.setWidth 32) <<< 12)
    | .AUIPC rd (.int64 imm) => setVal rd (cpc + ((imm.toBitVec.setWidth 32) <<< 12))
    | .ADDI rd rs1 (.int64 imm) =>
      match regs.get rs1 with
      | .ptr t b o => some ⟨npc, regs.set rd (.ptr t b (o + imm.toBitVec.setWidth 32)), mem⟩
      | .val v => setVal rd (v + imm.toBitVec.setWidth 32)
    | .SLTIU rd rs1 (.int64 imm) =>
      setVal rd (if (regs.get rs1).eval.ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32)
    | .ANDI rd rs1 (.int64 imm) =>
      setVal rd ((regs.get rs1).eval &&& imm.toBitVec.setWidth 32)
    | .SLLI rd rs1 sh =>
      if Nat.blt sh 32 then setVal rd ((regs.get rs1).eval <<< sh) else none
    | .ADD rd rs1 rs2 =>
      match regs.get rs1, regs.get rs2 with
      | .ptr t b o, .val v | .val v, .ptr t b o =>
        some ⟨npc, regs.set rd (.ptr t b (o + v)), mem⟩
      | .val v1, .val v2 => setVal rd (v1 + v2)
      | .ptr _ b1 o1, .ptr _ b2 o2 => setVal rd ((b1 + o1) + (b2 + o2))
    | .SUB rd rs1 rs2 => setVal rd ((regs.get rs1).eval - (regs.get rs2).eval)
    | .SLTU rd rs1 rs2 =>
      setVal rd (if (regs.get rs1).eval.ult (regs.get rs2).eval then 1#32 else 0#32)
    | .SRL rd rs1 rs2 =>
      setVal rd ((regs.get rs1).eval.ushiftRight ((regs.get rs2).eval.toNat % 32))
    | .OR rd rs1 rs2 => setVal rd ((regs.get rs1).eval ||| (regs.get rs2).eval)
    | .MUL rd rs1 rs2 => setVal rd ((regs.get rs1).eval * (regs.get rs2).eval)
    | .MULHU rd rs1 rs2 => setVal rd (rvMulhu (regs.get rs1).eval (regs.get rs2).eval)
    | .JAL rd (.int64 imm) =>
      let dst := cpc + imm.toBitVec.setWidth 32
      if (dst.toNat % 2 == 0) && decide (0 ≤ (cpc.toNat : Int) + imm.toInt) &&
          decide ((cpc.toNat : Int) + imm.toInt < 2 ^ 32) then
        some ⟨dst, regs.set rd (.val npc), mem⟩
      else none
    | .JALR rd rs1 (.int64 imm) =>
      let base := (regs.get rs1).eval
      let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
      if dst.toNat % 2 == 0 then some ⟨dst, regs.set rd (.val npc), mem⟩ else none
    | _ => none

def p384SymMem (sz : Nat) (op : Operation) (cs : P384SymState) : Option P384SymState :=
  match cs with
  | ⟨cpc, regs, mem⟩ =>
    let npc := cpc + BitVec.ofNat 32 sz
    match op with
    | .LW rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.word _ nWords words) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            some ⟨npc, regs.set rd (.val (words (eff.toNat / 4))), mem⟩
          else none
        | _ => none
      | .val base =>
        let addr := base + imm.toBitVec.setWidth 32
        if mem.hasRodata && Nat.ble P384_RODATA_BASE.toNat addr.toNat then
          let roOff := addr.toNat - P384_RODATA_BASE.toNat
          if (addr.toNat % 4 == 0) && Nat.ble (roOff + 4) p384RodataSize then
            some ⟨npc, regs.set rd (.val (p384U32At (p384TextSize + roOff))), mem⟩
          else none
        else none
    | .SW rs2 { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.word base nWords words) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            let idx := eff.toNat / 4
            let v := (regs.get rs2).eval
            let r' := P384Region.word base nWords (fun j => if j == idx then v else words j)
            some ⟨npc, regs, mem.set tag r'⟩
          else none
        | _ => none
      | _ => none
    | .LBU rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte _ nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            some ⟨npc, regs.set rd (.val ((bytes eff.toNat).toBitVec.zeroExtend 32)), mem⟩
          else none
        | _ => none
      | .val base =>
        let addr := base + imm.toBitVec.setWidth 32
        if mem.hasRodata && Nat.ble P384_RODATA_BASE.toNat addr.toNat then
          let roOff := addr.toNat - P384_RODATA_BASE.toNat
          if Nat.blt roOff p384RodataSize then
            some ⟨npc, regs.set rd
              (.val ((p384ByteAt (p384TextSize + roOff)).toBitVec.zeroExtend 32)), mem⟩
          else none
        else none
    | .LB rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte _ nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            some ⟨npc, regs.set rd (.val ((bytes eff.toNat).toBitVec.signExtend 32)), mem⟩
          else none
        | _ => none
      | _ => none
    | .SB rs2 { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte base nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            let idx := eff.toNat
            let b := UInt8.ofBitVec ((regs.get rs2).eval.setWidth 8)
            let r' := P384Region.byte base nBytes (fun j => if j == idx then b else bytes j)
            some ⟨npc, regs, mem.set tag r'⟩
          else none
        | _ => none
      | _ => none
    | _ => none

def p384SymOp (sz : Nat) (op : Operation) (cs : P384SymState) : Option P384SymState :=
  match p384SymAlu sz op cs with
  | some s => some s
  | none => p384SymMem sz op cs

def p384SymTrace : List (BitVec 32 × Nat × Operation) → P384SymState → Option P384SymState
  | [], cs => some cs
  | (pc, sz, op) :: rest, cs =>
    if cs.pc == pc then
      match p384SymOp sz op cs with
      | none => none
      | some cs' => p384SymTrace rest cs'
    else none

/-- Fetch-decode-execute one instruction directly from `p384Bytes` via O(3) `p384FetchDecode`. -/
def p384SymStep (cs : P384SymState) : Option P384SymState :=
  if p384PcSafe cs.pc then
    match p384FetchDecode cs.pc with
    | some (sz, ⟨op⟩) => p384SymOp sz op cs
    | none => none
  else none

/-- Execute `n` consecutive straight-line instructions directly from `p384Bytes`! -/
def p384SymRun : Nat → P384SymState → Option P384SymState
  | 0, cs => some cs
  | n + 1, cs =>
    match p384SymStep cs with
    | some cs' => p384SymRun n cs'
    | none => none

/-! ## 4. Separation-Logic Region Split, Update, & Focus Lemmas -/

theorem p384PcSafe_add_sz {pc : BitVec 32} {sz : Nat}
    (hSafe : p384PcSafe pc) (hSz : sz ≤ 4) : pc.toNat + sz < 2 ^ 32 := by
  have hLim : PC_PANIC_FMT.toNat + 4 < 2 ^ 32 := by decide
  have := hSafe.2.1; omega

theorem bv32_align4_add {b o : BitVec 32} (hb : b.toNat % 4 = 0)
    (ho : o.toNat % 4 = 0) : (b + o).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]
  have hd : 4 ∣ 2 ^ 32 := ⟨2 ^ 30, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hd]; omega

theorem isAligned_W32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true :=
  (isAligned_iff_mod .W32 a).mpr h

private theorem flatMap_len4 (xs : List Nat) (f : Nat → List UInt8)
    (hf : ∀ x, (f x).length = 4) : (xs.flatMap f).length = 4 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, hf, ih]; omega

theorem p384Range_split_at (n idx : Nat) (h : idx < n) :
    List.range n = List.range idx ++ (idx :: (List.range (n - idx - 1)).map (· + (idx + 1))) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases he : idx = k
    · subst he; simp [List.range_succ]
    · have hk : idx < k := by omega
      have hsub : k + 1 - idx - 1 = (k - idx - 1) + 1 := by omega
      rw [List.range_succ, ih hk, hsub, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, show k - idx - 1 + (idx + 1) = k by omega]
      simp [List.append_assoc]

private theorem flatMap_congr {α : Type} (xs : List α) (f g : α → List UInt8)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem word_sep_split (base : BitVec 32) (nWords idx : Nat)
    (words : Nat → BitVec 32) (hIdx : idx < nWords) (hSz : 4 * nWords ≤ 2 ^ 32) :
    let pfx := (List.range idx).flatMap (fun i => Int.toBytes 4 (words i).toInt)
    let sfx := ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
      (fun i => Int.toBytes 4 (words i).toInt)
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (4 * idx + 4)))
    Eq (((List.range nWords).flatMap (fun i => Int.toBytes 4 (words i).toInt)).At base) =
      Eq ((Int.toBytes 4 (words idx).toInt).At (base + BitVec.ofNat 32 (4 * idx))) ⋆ R := by
  intro pfx sfx R
  have hPfxLen : pfx.length = 4 * idx := by
    rw [flatMap_len4 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  have hSfxLen : sfx.length = 4 * (nWords - idx - 1) := by
    rw [flatMap_len4 _ _ (fun _ => Int.toBytes_length 4 _), List.length_map, List.length_range]
  have hCurLen : (Int.toBytes 4 (words idx).toInt).length = 4 := Int.toBytes_length 4 _
  have hTot : 4 * idx + (4 + 4 * (nWords - idx - 1)) = 4 * nWords := by omega
  have hBytesEq :
      (List.range nWords).flatMap (fun i => Int.toBytes 4 (words i).toInt) =
      pfx ++ (Int.toBytes 4 (words idx).toInt ++ sfx) := by
    rw [p384Range_split_at nWords idx hIdx, List.flatMap_append, List.flatMap_cons]
  rw [hBytesEq]
  rw [Mem.At_append_sep pfx _ base
        (by rw [hPfxLen, List.length_append, hCurLen, hSfxLen, hTot]; exact hSz)]
  rw [Mem.At_append_sep (Int.toBytes 4 (words idx).toInt) sfx _
        (by rw [hCurLen, hSfxLen]; omega)]
  rw [hPfxLen, hCurLen, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Std.ExtHashMap.sep_comm (Eq (pfx.At base)), Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm (Eq (sfx.At _)) (Eq (pfx.At base))]

theorem word_update_eq (base : BitVec 32) (nWords idx : Nat)
    (words : Nat → BitVec 32) (v : BitVec 32) (hIdx : idx < nWords)
    (hSz : 4 * nWords ≤ 2 ^ 32) :
    let words' := fun j => if j == idx then v else words j
    let pfx := (List.range idx).flatMap (fun i => Int.toBytes 4 (words i).toInt)
    let sfx := ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
      (fun i => Int.toBytes 4 (words i).toInt)
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (4 * idx + 4)))
    Eq (((List.range nWords).flatMap (fun i => Int.toBytes 4 (words' i).toInt)).At base) =
      Eq ((Int.toBytes 4 v.toInt).At (base + BitVec.ofNat 32 (4 * idx))) ⋆ R := by
  intro words' pfx sfx R
  have hSp := word_sep_split base nWords idx words' hIdx hSz
  dsimp only at hSp
  have hCur : words' idx = v := by simp [words']
  have hPfx : (List.range idx).flatMap (fun i => Int.toBytes 4 (words' i).toInt) = pfx := by
    apply flatMap_congr; intro i hi; rw [List.mem_range] at hi
    simp [words', Nat.ne_of_lt hi]
  have hSfx : ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
      (fun i => Int.toBytes 4 (words' i).toInt) = sfx := by
    apply flatMap_congr; intro i hi; rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
    simp [words', show x + (idx + 1) ≠ idx by omega]
  rw [hCur, hPfx, hSfx] at hSp
  exact hSp

theorem byte_sep_split (base : BitVec 32) (nBytes idx : Nat)
    (bytes : Nat → UInt8) (hIdx : idx < nBytes) (hSz : nBytes ≤ 2 ^ 32) :
    let pfx := (List.range idx).map bytes
    let sfx := ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (idx + 1)))
    Eq (((List.range nBytes).map bytes).At base) =
      Eq (([bytes idx]).At (base + BitVec.ofNat 32 idx)) ⋆ R := by
  intro pfx sfx R
  have hPfxLen : pfx.length = idx := by rw [List.length_map, List.length_range]
  have hSfxLen : sfx.length = nBytes - idx - 1 := by
    rw [List.length_map, List.length_map, List.length_range]
  have hBytesEq : (List.range nBytes).map bytes = pfx ++ ([bytes idx] ++ sfx) := by
    rw [p384Range_split_at nBytes idx hIdx, List.map_append, List.map_cons]; rfl
  rw [hBytesEq]
  rw [Mem.At_append_sep pfx _ base (by rw [hPfxLen, List.length_append, hSfxLen]; simp; omega)]
  rw [Mem.At_append_sep [bytes idx] sfx _ (by rw [hSfxLen]; simp; omega)]
  rw [hPfxLen, List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Std.ExtHashMap.sep_comm (Eq (pfx.At base)), Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm (Eq (sfx.At _)) (Eq (pfx.At base))]

theorem byte_update_eq (base : BitVec 32) (nBytes idx : Nat)
    (bytes : Nat → UInt8) (b : UInt8) (hIdx : idx < nBytes) (hSz : nBytes ≤ 2 ^ 32) :
    let bytes' := fun j => if j == idx then b else bytes j
    let pfx := (List.range idx).map bytes
    let sfx := ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (idx + 1)))
    Eq (((List.range nBytes).map bytes').At base) =
      Eq (([b]).At (base + BitVec.ofNat 32 idx)) ⋆ R := by
  intro bytes' pfx sfx R
  have hSp := byte_sep_split base nBytes idx bytes' hIdx hSz
  dsimp only at hSp
  have hCur : bytes' idx = b := by simp [bytes']
  have hPfx : (List.range idx).map bytes' = pfx := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    simp [bytes', Nat.ne_of_lt hi]
  have hSfx : ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes' = sfx := by
    apply List.map_congr_left; intro i hi; rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
    simp [bytes', show x + (idx + 1) ≠ idx by omega]
  rw [hCur, hPfx, hSfx] at hSp
  exact hSp

private theorem nat_or_shiftLeft_eq_add (lo hi s : Nat) (hLo : lo < 2 ^ s) :
    lo ||| (hi <<< s) = lo + hi * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_comm, Nat.mul_comm,
    Nat.testBit_two_pow_mul_add _ hLo]
  by_cases hk : k < s
  · have hge : ¬ (s ≤ k) := by omega
    simp [hk, hge]
  · have hge : s ≤ k := by omega
    have hlt : lo.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLo (Nat.pow_le_pow_right (by decide) hge))
    simp [hk, hge, hlt]

theorem toBytes_4_u32_of_bytes (b0 b1 b2 b3 : UInt8) :
    Int.toBytes 4 (BitVec.ofNat 32
      (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24))).toInt =
      [b0, b1, b2, b3] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hSum : b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24) =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
    rw [nat_or_shiftLeft_eq_add b0.toNat b1.toNat 8 h0,
        nat_or_shiftLeft_eq_add _ b2.toNat 16 (by omega),
        nat_or_shiftLeft_eq_add _ b3.toNat 24 (by omega)]
  rw [hSum]
  let n : Nat := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
  have hn : n < 2 ^ 32 := by omega
  have hToNat : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have hToInt : (BitVec.ofNat 32 n).toInt = (n : Int) ∨
      (BitVec.ofNat 32 n).toInt = (n : Int) - 4294967296 := by
    rw [BitVec.toInt_eq_toNat_cond, hToNat]
    split
    · left; rfl
    · right; omega
  have hB : ∀ x : Int,
      x = (n : Int) ∨ x = (n : Int) - 4294967296 →
      Int.toBytes 4 x = [b0, b1, b2, b3] := by
    intro x hx
    have hE0 : (x % 256).toNat = b0.toNat := by omega
    have hE1 : (x / 256 % 256).toNat = b1.toNat := by omega
    have hE2 : (x / 256 / 256 % 256).toNat = b2.toNat := by omega
    have hE3 : (x / 256 / 256 / 256 % 256).toNat = b3.toNat := by omega
    simp only [Int.toBytes, Int.take, show (2 : Int) ^ 8 = 256 by decide,
      hE0, hE1, hE2, hE3, Nat.toUInt8, UInt8.ofNat_toNat]
  exact hB _ hToInt

theorem rodata_sep_eq_bytes :
    P384RodataSep =
      Eq (((List.range p384RodataSize).map (fun i => p384ByteAt (p384TextSize + i))).At
        P384_RODATA_BASE) := by
  have hGo : ∀ n : Nat,
      (List.range n).flatMap (fun i => Int.toBytes 4 (p384RodataWord i).toInt) =
        (List.range (4 * n)).map (fun i => p384ByteAt (p384TextSize + i)) := fun n => by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, show 4 * (k + 1) = 4 * k + 4 by omega, List.range_add, List.map_append]
      congr 1
      unfold p384RodataWord p384U32At
      rw [show p384TextSize + 4 * k + 1 = p384TextSize + (4 * k + 1) by omega,
          show p384TextSize + 4 * k + 2 = p384TextSize + (4 * k + 2) by omega,
          show p384TextSize + 4 * k + 3 = p384TextSize + (4 * k + 3) by omega,
          toBytes_4_u32_of_bytes]
      rfl
  unfold P384RodataSep P384Region.asSep P384Region.toBytes P384Region.base
  dsimp only
  rw [hGo (p384RodataSize / 4)]
  rfl

theorem rodata_sep_split1 {roOff : Nat} (hBnd : roOff < p384RodataSize) :
    ∃ R : Mem 32 → Prop,
      P384RodataSep =
        Eq (([p384ByteAt (p384TextSize + roOff)]).At
          (P384_RODATA_BASE + BitVec.ofNat 32 roOff)) ⋆ R := by
  rw [rodata_sep_eq_bytes]
  have hSp := byte_sep_split P384_RODATA_BASE p384RodataSize roOff
    (fun i => p384ByteAt (p384TextSize + i)) hBnd (by decide)
  exact ⟨_, hSp⟩

theorem rodata_sep_split4 {roOff : Nat} (hAl : roOff % 4 = 0) (hBnd : roOff + 4 ≤ p384RodataSize) :
    ∃ R : Mem 32 → Prop,
      P384RodataSep =
        Eq ((Int.toBytes 4 (p384U32At (p384TextSize + roOff)).toInt).At
          (P384_RODATA_BASE + BitVec.ofNat 32 roOff)) ⋆ R := by
  have hIdx : roOff / 4 < p384RodataSize / 4 := by omega
  have hSz : 4 * (p384RodataSize / 4) ≤ 2 ^ 32 := by decide
  have hMul : 4 * (roOff / 4) = roOff := by omega
  have hSp := word_sep_split P384_RODATA_BASE (p384RodataSize / 4) (roOff / 4)
    p384RodataWord hIdx hSz
  dsimp only at hSp
  have hW : p384RodataWord (roOff / 4) = p384U32At (p384TextSize + roOff) := by
    unfold p384RodataWord; rw [hMul]
  rw [hW, hMul] at hSp
  exact ⟨_, hSp⟩

private theorem sep_rot7 (A B C D E F G H : Mem 32 → Prop) :
    ((A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) ⋆ H) =
      (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ H))))))) := by
  simp only [Std.ExtHashMap.sep_assoc]

theorem p384Mem_focus (m : P384Mem) (tag : Nat) (r : P384Region)
    (frame : Mem 32 → Prop) (dmem : Mem 32)
    (hGet : m.get tag = some r) (hM : m.Matches frame dmem) :
    ∃ rest : Mem 32 → Prop,
      r.Valid ∧ (dmem =⋆ r.asSep ⋆ rest) ∧
      ∀ (r' : P384Region) (dmem' : Mem 32),
        r'.Valid → (dmem' =⋆ r'.asSep ⋆ rest) → (m.set tag r').Matches frame dmem' := by
  rcases hM with ⟨hv0, hv1, hv2, hv3, hv4, hv5, hsep⟩
  unfold P384Mem.asSep at hsep
  rw [sep_rot7] at hsep
  match tag with
  | 0 =>
    dsimp only [P384Mem.get] at hGet; injection hGet with hEq; subst hEq
    refine ⟨_, hv0, hsep, fun r' dmem' hv' hsep' => ⟨hv', hv1, hv2, hv3, hv4, hv5, ?_⟩⟩
    unfold P384Mem.asSep; rw [sep_rot7]; exact hsep'
  | 1 =>
    dsimp only [P384Mem.get] at hGet; injection hGet with hEq; subst hEq
    rw [Std.ExtHashMap.sep_comm_l m.r0.asSep m.r1.asSep] at hsep
    refine ⟨_, hv1, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv', hv2, hv3, hv4, hv5, ?_⟩⟩
    change ((m.r0.asSep ⋆ (r'.asSep ⋆ (m.r2.asSep ⋆ (m.r3.asSep ⋆ (m.r4.asSep ⋆
    (m.r5.asSep ⋆ m.roSep)))))) ⋆ frame) dmem'
    rw [sep_rot7, Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 2 =>
    dsimp only [P384Mem.get] at hGet; injection hGet with hEq; subst hEq
    rw [Std.ExtHashMap.sep_comm_l m.r1.asSep m.r2.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r2.asSep] at hsep
    refine ⟨_, hv2, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv', hv3, hv4, hv5, ?_⟩⟩
    change ((m.r0.asSep ⋆ (m.r1.asSep ⋆ (r'.asSep ⋆ (m.r3.asSep ⋆ (m.r4.asSep ⋆
    (m.r5.asSep ⋆ m.roSep)))))) ⋆ frame) dmem'
    rw [sep_rot7, Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 3 =>
    dsimp only [P384Mem.get] at hGet; injection hGet with hEq; subst hEq
    rw [Std.ExtHashMap.sep_comm_l m.r2.asSep m.r3.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep m.r3.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r3.asSep] at hsep
    refine ⟨_, hv3, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv2, hv', hv4, hv5, ?_⟩⟩
    change ((m.r0.asSep ⋆ (m.r1.asSep ⋆ (m.r2.asSep ⋆ (r'.asSep ⋆ (m.r4.asSep ⋆
    (m.r5.asSep ⋆ m.roSep)))))) ⋆ frame) dmem'
    rw [sep_rot7, Std.ExtHashMap.sep_comm_l m.r2.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 4 =>
    dsimp only [P384Mem.get] at hGet; injection hGet with hEq; subst hEq
    rw [Std.ExtHashMap.sep_comm_l m.r3.asSep m.r4.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep m.r4.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep m.r4.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r4.asSep] at hsep
    refine ⟨_, hv4, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv2, hv3, hv', hv5, ?_⟩⟩
    change ((m.r0.asSep ⋆ (m.r1.asSep ⋆ (m.r2.asSep ⋆ (m.r3.asSep ⋆ (r'.asSep ⋆
    (m.r5.asSep ⋆ m.roSep)))))) ⋆ frame) dmem'
    rw [sep_rot7, Std.ExtHashMap.sep_comm_l m.r3.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | 5 =>
    dsimp only [P384Mem.get] at hGet; injection hGet with hEq; subst hEq
    rw [Std.ExtHashMap.sep_comm_l m.r4.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r3.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep m.r5.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep m.r5.asSep] at hsep
    refine ⟨_, hv5, hsep, fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv2, hv3, hv4, hv', ?_⟩⟩
    change ((m.r0.asSep ⋆ (m.r1.asSep ⋆ (m.r2.asSep ⋆ (m.r3.asSep ⋆ (m.r4.asSep ⋆
    (r'.asSep ⋆ m.roSep)))))) ⋆ frame) dmem'
    rw [sep_rot7, Std.ExtHashMap.sep_comm_l m.r4.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r3.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r2.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r1.asSep r'.asSep,
        Std.ExtHashMap.sep_comm_l m.r0.asSep r'.asSep]; exact hsep'
  | _ + 6 => cases hGet

theorem p384Mem_focus_rodata (m : P384Mem) (frame : Mem 32 → Prop) (dmem : Mem 32)
    (hRo : m.hasRodata = true) (hM : m.Matches frame dmem) :
    ∃ rest : Mem 32 → Prop, dmem =⋆ P384RodataSep ⋆ rest := by
  rcases hM with ⟨_, _, _, _, _, _, hsep⟩
  unfold P384Mem.asSep P384Mem.roSep at hsep
  rw [hRo] at hsep; simp only [↓reduceIte] at hsep
  rw [sep_rot7,
      Std.ExtHashMap.sep_comm_l m.r5.asSep P384RodataSep,
      Std.ExtHashMap.sep_comm_l m.r4.asSep P384RodataSep,
      Std.ExtHashMap.sep_comm_l m.r3.asSep P384RodataSep,
      Std.ExtHashMap.sep_comm_l m.r2.asSep P384RodataSep,
      Std.ExtHashMap.sep_comm_l m.r1.asSep P384RodataSep,
      Std.ExtHashMap.sep_comm_l m.r0.asSep P384RodataSep] at hsep
  exact ⟨_, hsep⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
