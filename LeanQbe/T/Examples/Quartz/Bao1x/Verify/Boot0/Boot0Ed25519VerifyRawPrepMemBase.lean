/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMath

/-!
# Bao1x Boot0 `verify_raw` Memory, Layout, & M0 MMIO Primitives
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` building blocks for `VerifyingKey::verify_raw` Segment A
(`0x6001_2cfe..0x6001_311a`):
1. `Bao1xMmioMemLayout`-preserving `CryptoSymV2` stepper (`cryptoSymTraceV2W_sound`,
   `symV2W_ckpt`, `symV2W_alu`) with write-mask SRAM safety (allowing read-only `.rodata` /
   flash / arbitrary-alignment `src` regions without requiring `InSramSpan src`).
2. Single-step M0 MMIO `.SW` (`boot0Step_m0_sw`) and layout-preserving `.SH`
   (`boot0Step_sh_3f72_layout`), plus `rfl`-identical `COMBOHASH` SHA-512 MMIO spec predicates.
3. **Zero-assumption `bao1xBoot0_memset_zero_any`** (`0x6001_3dfc`, all 35 insns, any `dst`
   alignment and any `n < 2 ^ 32` in SRAM, preserving `Bao1xMmioMemLayout` & `rvCalleeSaved`).
4. **Zero-assumption `bao1xBoot0_memcpy_m0_to_sram_64`** (`0x6001_3df4`, 64-byte M0 MMIO
   `0x4002_0600 → dst` digest copy, emitting 16 ordered M0 `.read` events into `mmioLog`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

public section

/-! ## 1. `InSramSpan`, Alignment, & `COMBOHASH` Spec Definitions -/

theorem sram_top_lt_pow32_vr : SRAM_TOP.toNat < 2 ^ 32 := by decide

theorem inSramSpan_noWrap {p : BitVec 32} {n : Nat} (h : InSramSpan p n) :
    p.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt h.2 sram_top_lt_pow32_vr

theorem inSramSpan_sub_vr {p : BitVec 32} {n off len : Nat} (h : InSramSpan p n)
    (hBnd : off + len ≤ n) : InSramSpan (p + BitVec.ofNat 32 off) len := by
  have hNW := inSramSpan_noWrap h
  have hAdd : (p + BitVec.ofNat 32 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [hAdd]; have := h.1; omega, by rw [hAdd]; have := h.2; omega⟩

theorem bv32_add_ofNat_toNat_vr {p : BitVec 32} {k : Nat} (h : p.toNat + k < 2 ^ 32) :
    (p + BitVec.ofNat 32 k).toNat = p.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt h]

theorem isAligned_w32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]; simp [h]

theorem isAligned_w16_of_mod2 {a : BitVec 32} (h : a.toNat % 2 = 0) :
    isAligned .W16 a = true := by
  unfold isAligned; dsimp only; rw [BitVec.getLsbD, Nat.testBit_zero]; simp [h]

theorem aligned4_neg_and3 {b : BitVec 32} (h4 : b.toNat % 4 = 0) :
    (0#32 - b) &&& 3#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub,
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (3#32 : BitVec 32).toNat = 3 from rfl,
      show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hb := b.isLt; omega

theorem aligned4_or_lt4 {b c : BitVec 32}
    (h4 : b.toNat % 4 = 0) (hc : c.toNat < 4) : (b ||| c) = b + c := by
  have hAnd : b &&& c = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · have hB : b.getLsbD i = false := by
        rw [BitVec.getLsbD]
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [Nat.testBit_zero]; simp [show b.toNat % 2 = 0 by omega]
        · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simp [show b.toNat / 2 % 2 = 0 by omega]
      simp [hB]
    · have hC : c.getLsbD i = false := by
        rw [BitVec.getLsbD]
        have hPow : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc hPow)
      simp [hC]
  exact (BitVec.add_eq_or_of_and_eq_zero b c hAnd).symm

theorem toBytes2_signExt_ofBytes (b0 b1 : UInt8) :
    Int.toBytes 2 ((((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32).setWidth 16).toInt) =
      [b0, b1] := by
  have hW : ((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32).setWidth 16 =
      BitVec.ofInt 16 (Int.ofBytes [b0, b1]) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 32 by omega]
  rw [hW, BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 2 [b0, b1] rfl

theorem byte4_split_2_2 (base : BitVec 32) (bs : Nat → UInt8) :
    (CryptoRegionV2.byte base 4 bs).asSep =
      (Eq ([bs 0, bs 1].At base)) ⋆ (Eq ([bs 2, bs 3].At (base + 2#32))) := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil]
  have hLen : [bs 0, bs 1].length + [bs 2, bs 3].length ≤ 2 ^ 32 := by simp
  exact Mem.At_append_sep [bs 0, bs 1] [bs 2, bs 3] base hLen

/-- `rfl`-identical to `Boot0ValidateSound.bytesU32LEAt` / `CombohashDriver.bytesU32LEAt`. -/
@[expose] def vrBytesU32LEAt (bs : List UInt8) (off : Nat) : BitVec 32 :=
  let b0 := (bs.getD off 0).toNat; let b1 := (bs.getD (off + 1) 0).toNat
  let b2 := (bs.getD (off + 2) 0).toNat; let b3 := (bs.getD (off + 3) 0).toNat
  BitVec.ofNat 32 (b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24))

/-- `rfl`-identical to `CombohashDriver.combohashSha512ChunkWrites`. -/
@[expose] def vrCombohashSha512ChunkWrites (chunk : List UInt8) (nBlocks : Nat) :
    List (MmioEvent 32) :=
  ((List.range (32 * nBlocks)).map fun j =>
    MmioEvent.write (HW_SEG_LKEY_MEM + 0x400#32 + BitVec.ofNat 32 (4 * j))
      (vrBytesU32LEAt chunk (4 * j)) 32) ++
  [ MmioEvent.write (HW_COMBOHASH_BASE + 0x10#32) (BitVec.ofNat 32 (nBlocks - 1)) 32,
    MmioEvent.write HW_COMBOHASH_BASE 1#32 32,
    MmioEvent.write (HW_COMBOHASH_BASE + 0x04#32) 0x5a#32 32 ]

/-- `rfl`-identical to `CombohashDriver.combohashPrefixWritesAux`. -/
@[expose] def vrCombohashPrefixWritesAux : Nat → List UInt8 → List (MmioEvent 32)
  | 0, _ => []
  | fuel + 1, bs =>
    let remBlocks := bs.length / 128
    if remBlocks = 0 then []
    else
      let c := min remBlocks 4
      vrCombohashSha512ChunkWrites (bs.take (128 * c)) c ++
        vrCombohashPrefixWritesAux fuel (bs.drop (128 * c))

/-- `rfl`-identical to `CombohashDriver.combohashPrefixWrites`. -/
@[expose] def vrCombohashPrefixWrites (prefixBytes : List UInt8) : List (MmioEvent 32) :=
  vrCombohashPrefixWritesAux (prefixBytes.length / 128) prefixBytes

/-- `rfl`-identical to `Boot0HashAndKatProof.CombohashDoneLiveness`. -/
@[expose] def vrCombohashDoneLiveness (env : MmioEnv 32) : Prop :=
  ∀ t : Nat, ∃ k : Nat,
    env.mmioRead (t + 3 * k) (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32

@[expose] def PC_COMBOHASH_SHA512_COMPRESS_BLOCKS : BitVec 32 := 0x6001_3d22#32

theorem sep_rw {P Q : Mem 32 → Prop} {d : Mem 32} (hEq : P = Q) (h : P d) : Q d := hEq ▸ h

theorem get_eq_of_rf {s1 s2 : MmioState 32} {r : Reg} {v : BitVec 32}
    (hR : s2.mach.data.regs = s1.mach.data.regs) (h : s1.mach.data.regs.get r = v) :
    s2.mach.data.regs.get r = v := by rw [hR]; exact h

theorem cal_eq_of_rf {s1 s2 : MmioState 32} {c : CalleeRegs}
    (hR : s2.mach.data.regs = s1.mach.data.regs) (h : rfCalleeRegs s1.mach.data.regs = c) :
    rfCalleeRegs s2.mach.data.regs = c := by rw [hR]; exact h

theorem hasOrderedMmio_join_vr {p1 p2 s1 s2 : List (MmioEvent 32)}
    (h1 : HasOrderedMmio p1 s1) (h2 : HasOrderedMmio p2 s2) :
    HasOrderedMmio (p2 ++ p1) (s1 ++ s2) := by
  have hSeg := HasOrderedMmio.of_segments [] [(p1, s1), (p2, s2)] (by
    intro seg hseg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl <;> assumption)
  simpa using hSeg

theorem hasOrderedMmio_rev_self_vr :
    ∀ evs : List (MmioEvent 32), HasOrderedMmio evs.reverse evs
  | [] => trivial
  | [_] => by simp [HasOrderedMmio]
  | _ :: e' :: rest =>
    ⟨(e' :: rest).reverse, [], by simp [List.reverse_cons], hasOrderedMmio_rev_self_vr (e' :: rest)⟩

theorem hasOrderedMmio_singleton_vr (e : MmioEvent 32) : HasOrderedMmio [e] [e] := by
  simp [HasOrderedMmio]

theorem hasOrderedMmio_nil_vr (p : List (MmioEvent 32)) : HasOrderedMmio p [] := trivial

/-! ## 2. Write-Masked `Bao1xMmioMemLayout`-Preserving `CryptoSymV2` Engine -/

/-- A `CryptoRegionV2` lies inside writable Bao1x SRAM. -/
@[expose] def CryptoRegionV2.InSramW : CryptoRegionV2 → Prop
  | .empty | .rodata _ _ => True
  | .word b n _ => InSramSpan b (4 * n)
  | .byte b n _ => InSramSpan b n
  | .wordTree .. => False

/-- Only regions tagged by `wmask` must lie in SRAM (read-only regions can live anywhere). -/
@[expose] def CryptoMemV2.InSramMask (wmask : Nat → Bool) (m : CryptoMemV2) : Prop :=
  (wmask 0 = true → m.r0.InSramW) ∧ (wmask 1 = true → m.r1.InSramW) ∧
  (wmask 2 = true → m.r2.InSramW) ∧ (wmask 3 = true → m.r3.InSramW) ∧
  (wmask 4 = true → m.r4.InSramW) ∧ (wmask 5 = true → m.r5.InSramW)

theorem inSramMask_empty :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).InSramMask (fun _ => false) :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem inSramMask_mk0 {r0 : CryptoRegionV2} (h0 : r0.InSramW) :
    (CryptoMemV2.mk r0 .empty .empty .empty .empty .empty).InSramMask (fun t => t == 0) :=
  ⟨fun _ => h0, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem inSramMask_mk01 {r0 r1 r2 : CryptoRegionV2} (h0 : r0.InSramW) (h1 : r1.InSramW) :
    (CryptoMemV2.mk r0 r1 r2 .empty .empty .empty).InSramMask (fun t => t < 2) :=
  ⟨fun _ => h0, fun _ => h1, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

/-- Check that any store instruction targets a `wmask`-approved SRAM region. -/
@[expose] def opStoreMaskOk (wmask : Nat → Bool) (regs : CryptoRegsV2) : Operation → Bool
  | .SW _ ⟨breg, _⟩ | .SB _ ⟨breg, _⟩ =>
    match regs.get breg with
    | .ptr tag _ _ => wmask tag
    | .val _ => false
  | _ => true

/-- Write-masked symbolic trace runner (identical to `cryptoSymTraceV2` when store tags pass). -/
@[expose] def cryptoSymTraceV2W (wmask : Nat → Bool) :
    List (BitVec 32 × Nat × Operation) → CryptoSymStateV2 → Option CryptoSymStateV2
  | [], cs => some cs
  | (pc, sz, op) :: rest, cs =>
    if cs.pc == pc && opStoreMaskOk wmask cs.regs op then
      match cryptoSymOpV2 sz op cs with
      | some cs' => cryptoSymTraceV2W wmask rest cs'
      | none => none
    else none

@[expose] def opNoStoreB : Operation → Bool | .SW _ _ | .SB _ _ => false | _ => true
@[expose] def trNoStoreB (tr : List (BitVec 32 × Nat × Operation)) : Bool :=
  tr.all fun (_, _, op) => opNoStoreB op

private theorem inSramMask_get {wmask : Nat → Bool} {m : CryptoMemV2} (h : m.InSramMask wmask)
    {tag : Nat} {r : CryptoRegionV2} (hw : wmask tag = true) (hg : m.get tag = some r) :
    r.InSramW := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩; rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  match tag with
  | 0 => cases hg; exact h0 hw | 1 => cases hg; exact h1 hw | 2 => cases hg; exact h2 hw
  | 3 => cases hg; exact h3 hw | 4 => cases hg; exact h4 hw | 5 => cases hg; exact h5 hw
  | _ + 6 => cases hg

private theorem inSramMask_set {wmask : Nat → Bool} {m : CryptoMemV2} (h : m.InSramMask wmask)
    (tag : Nat) {r : CryptoRegionV2} (hr : wmask tag = true → r.InSramW) :
    (m.set tag r).InSramMask wmask := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩; rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  match tag with
  | 0 => exact ⟨hr, h1, h2, h3, h4, h5⟩ | 1 => exact ⟨h0, hr, h2, h3, h4, h5⟩
  | 2 => exact ⟨h0, h1, hr, h3, h4, h5⟩ | 3 => exact ⟨h0, h1, h2, hr, h4, h5⟩
  | 4 => exact ⟨h0, h1, h2, h3, hr, h5⟩ | 5 => exact ⟨h0, h1, h2, h3, h4, hr⟩
  | _ + 6 => exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem baseOf_of_get_vr {m : CryptoMemV2} {tag : Nat} {r : CryptoRegionV2}
    (hg : m.get tag = some r) : m.baseOf tag = r.base := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩
  match tag with | 0 | 1 | 2 | 3 | 4 | 5 => cases hg; rfl | _ + 6 => cases hg

private theorem cregs_withSet_eq_vr {α : Type} (cr : CryptoRegsV2) (r : Reg) (v : RVal)
    (k : CryptoRegsV2 → α) : cr.withSet r v k = k (cr.set r v) := by
  have hrq : ∀ {β} (q : RQuad) (i : Nat) (v : RVal) (f : RQuad → β),
      q.withSet i v f = f (q.set i v) := fun q i v f => by
    cases q; match i with | 0 | 1 | 2 | _ + 3 => rfl
  have hrb : ∀ {β} (b : RBank16) (i : Nat) (v : RVal) (f : RBank16 → β),
      b.withSet i v f = f (b.set i v) := fun b i v f => by
    cases b; dsimp only [RBank16.withSet, RBank16.set]
    split; · rw [hrq, hrq]; rfl
    · split; · rw [hrq, hrq]; rfl
      · split <;> (rw [hrq, hrq]; rfl)
  dsimp only [CryptoRegsV2.withSet, CryptoRegsV2.set]
  split; · rfl
  · cases cr; split <;> (rw [hrb, hrb]; rfl)

private theorem cmem_withSet_eq_vr {α : Type} (m : CryptoMemV2) (tag : Nat) (r : CryptoRegionV2)
    (k : CryptoMemV2 → α) : m.withSet tag r k = k (m.set tag r) := by
  cases m; match tag with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem mmioSteps_one_inv_vr {img : ByteArray} {baseAddr : BitVec 32} {env : MmioEnv 32}
    {s0 s1 : MmioState 32} :
    MmioByteSteps bao1xCfg img baseAddr env 1 s0 s1 → MmioByteStep bao1xCfg img baseAddr env s0 s1
  | .step hs (.refl _) => hs

private def IsNoStoreOpW : Operation → Prop
  | .LUI _ (.int64 _) | .AUIPC _ (.int64 _) | .ADDI _ _ (.int64 _) | .SLTI _ _ (.int64 _)
  | .SLTIU _ _ (.int64 _) | .XORI _ _ (.int64 _) | .ORI _ _ (.int64 _) | .ANDI _ _ (.int64 _)
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _ | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _
  | .SLT _ _ _ | .SLTU _ _ _ | .XOR _ _ _ | .SRL _ _ _ | .SRA _ _ _ | .OR _ _ _
  | .AND _ _ _ | .MUL _ _ _ | .MULHU _ _ _ | .JAL _ (.int64 _) | .JALR _ _ (.int64 _)
  | .LW _ ⟨_, .int64 _⟩ | .LBU _ ⟨_, .int64 _⟩ | .LB _ ⟨_, .int64 _⟩ => True
  | _ => False

private theorem evalMmio_ite {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} {c : Bool} {e1 e2 : Kraken.RISCV.Effects 32}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)} {P : Prop}
    (h : evalEffectsMmio .M env stIn tick log (if c then e1 else e2) uCause = some (mach', log'))
    (h1 : evalEffectsMmio .M env stIn tick log e1 uCause = some (mach', log') → P)
    (h2 : evalEffectsMmio .M env stIn tick log e2 uCause = some (mach', log') → P) : P := by
  cases c with | true => exact h1 h | false => exact h2 h

private theorem evalMmio_pite {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause : Nat} {log : List (MmioEvent 32)} {p : Prop} [Decidable p]
    {e1 e2 : Kraken.RISCV.Effects 32} {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    {P : Prop}
    (h : evalEffectsMmio .M env stIn tick log (if p then e1 else e2) uCause = some (mach', log'))
    (h1 : evalEffectsMmio .M env stIn tick log e1 uCause = some (mach', log') → P)
    (h2 : evalEffectsMmio .M env stIn tick log e2 uCause = some (mach', log') → P) : P := by
  by_cases hp : p <;> (simp only [hp, ↓reduceIte] at h; first | exact h1 h | exact h2 h)

private theorem evalMmio_noStore_dmem {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause sz : Nat} {log : List (MmioEvent 32)} {op : Operation}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hEq : evalEffectsMmio .M env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log'))
    (hOp : IsNoStoreOpW op) : mach'.data.dmem = stIn.data.dmem := by
  unfold execDecoded Instr.interp Operation.interp at hEq
  dsimp only [evalEffectsMmio, Config.bits, Config.hasM, Config.ialign, Xlen.bits, bao1xCfg] at hEq
  cases op with
  | LUI _ c | AUIPC _ c | ADDI _ _ c | SLTI _ _ c | SLTIU _ _ c
  | XORI _ _ c | ORI _ _ c | ANDI _ _ c =>
    cases c with
    | int64 _ =>
      unfold MachineData.setReg at hEq; dsimp only [evalEffectsMmio] at hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rw [← hEq.1]
    | _ => cases hOp
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    by_cases hSh : sh < 32
    · simp only [hSh, decide_true] at hEq; unfold MachineData.setReg at hEq
      dsimp only [evalEffectsMmio] at hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rw [← hEq.1]
    · simp only [hSh, decide_false, evalEffectsMmio] at hEq
      split at hEq
      · cases hEq
      · simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rw [← hEq.1]; rfl
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _
  | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    unfold MachineData.setReg at hEq; dsimp only [evalEffectsMmio] at hEq
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rw [← hEq.1]
  | JAL _ c | JALR _ _ c =>
    cases c with
    | int64 _ =>
      unfold MachineData.setReg at hEq; dsimp only at hEq
      exact evalMmio_pite hEq
        (fun h => by simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1])
        (fun h => by
          simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl)
    | _ => cases hOp
  | LW _ me | LBU _ me | LB _ me =>
    cases me with | mk b off => cases off with
    | int64 _ =>
      unfold MachineData.load MachineData.setReg at hEq; dsimp only at hEq
      refine evalMmio_ite hEq (fun h => by
        simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl)
        (fun h => by
          rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)] at h
          cases hL : Mem.loadInt stIn.data.dmem _ _ <;>
            (rw [hL] at h; simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
             rw [← h.1]))
    | _ => cases hOp
  | _ => cases hOp

private theorem evalMmio_store_layout {env : MmioEnv 32} {stIn : MachineState 32}
    {tick uCause sz : Nat} {log : List (MmioEvent 32)} (isW : Bool) {rs2 breg : Reg} {imm : Int64}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hEq : evalEffectsMmio .M env stIn tick log
      (execDecoded bao1xCfg stIn sz ⟨if isW then .SW rs2 ⟨breg, .int64 imm⟩
        else .SB rs2 ⟨breg, .int64 imm⟩⟩ .done) uCause = some (mach', log'))
    (hLay : Bao1xMmioMemLayout stIn.data.dmem)
    (hSpan : InSramSpan (stIn.data.regs.get breg + imm.toBitVec.setWidth 32)
      (if isW then 4 else 1)) : Bao1xMmioMemLayout mach'.data.dmem := by
  cases isW <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hEq hSpan
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval at hEq
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, ConstExpr.interp!] at hEq
    exact evalMmio_ite hEq
      (fun h => by
        simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hLay)
      (fun h => by
        rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl)] at h
        cases hL : Mem.loadInt stIn.data.dmem
            (stIn.data.regs.get breg + imm.toBitVec.setWidth 32) _ with
        | none =>
          rw [hL] at h; simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact hLay
        | some _ =>
          rw [hL] at h; simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact sram_storeInt_preserves_layout hLay hSpan _))

private theorem mmioStep_execDecoded_vr {img : ByteArray} {env : MmioEnv 32}
    {st st' : MmioState 32} {pc : BitVec 32} {sz : Nat} {op : Operation}
    (hPc : st.mach.pc = pc64 pc)
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨op⟩ .done)
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env st st') :
    let stIn : MachineState 32 :=
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, pc64 pc⟩
    ∃ log', evalEffectsMmio .M env stIn st.tick st.mmioLog
      (execDecoded bao1xCfg stIn sz ⟨op⟩ .done)
      (unalignedCauseOfStep bao1xCfg img BOOT0_START (pc64 pc)) = some (st'.mach, log') := by
  rcases hStep with ⟨_, hEv⟩; dsimp only at hEv; rw [hPc, hStepB] at hEv
  split at hEv
  · rename_i mach' log' hEq; rw [hEv]; exact ⟨log', hEq⟩
  · exact False.elim hEv

private theorem cryptoSymAluV2_mem_eq_vr {sz : Nat} {op : Operation}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {sA : CryptoSymStateV2}
    (hA : cryptoSymAluV2 sz op ⟨cpc, regs, mem⟩ = some sA) :
    IsNoStoreOpW op ∧ sA.mem = mem := by
  have hWs : ∀ {rd v npc}, regs.withSet rd v (fun r' => some ⟨npc, r', mem⟩) = some sA →
      sA.mem = mem := fun h => by
    rw [cregs_withSet_eq_vr] at h; injection h with he; subst he; rfl
  have hIf : ∀ {c : Bool} {o : Option CryptoSymStateV2},
      (if c then o else none) = some sA → o = some sA := fun {c} {_} h => by
    cases c with | false => cases h | true => exact h
  have hWv1 : ∀ {x} {f : BitVec 32 → Option CryptoSymStateV2},
      withVal1 x f = some sA → (∀ v, f v = some sA → sA.mem = mem) → sA.mem = mem :=
    fun {x} {_} h hf => by unfold withVal1 at h; cases x <;> exact hf _ h
  have hWv2 : ∀ {x y} {f : BitVec 32 → BitVec 32 → Option CryptoSymStateV2},
      withVal2 x y f = some sA → (∀ v1 v2, f v1 v2 = some sA → sA.mem = mem) → sA.mem = mem :=
    fun {x} {y} {_} h hf => by unfold withVal2 at h; cases x <;> cases y <;> exact hf _ _ h
  cases op with
  | LUI _ c | AUIPC _ c =>
    cases c with | int64 _ => unfold cryptoSymAluV2 at hA; exact ⟨trivial, hWs hA⟩ | _ => cases hA
  | ADDI _ rs1 c =>
    cases c with
    | int64 _ =>
      unfold cryptoSymAluV2 at hA; dsimp only at hA; refine ⟨trivial, ?_⟩
      cases hG : regs.get rs1 <;> (rw [hG] at hA; exact hWs hA)
    | _ => cases hA
  | SLTI _ _ c | SLTIU _ _ c | XORI _ _ c | ORI _ _ c | ANDI _ _ c =>
    cases c with
    | int64 _ => unfold cryptoSymAluV2 at hA; exact ⟨trivial, hWv1 hA (fun _ h => hWs h)⟩
    | _ => cases hA
  | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ =>
    unfold cryptoSymAluV2 at hA; dsimp only at hA
    exact ⟨trivial, hWv1 (hIf hA) (fun _ h => hWs h)⟩
  | ADD _ rs1 rs2 =>
    unfold cryptoSymAluV2 at hA; dsimp only at hA; refine ⟨trivial, ?_⟩
    cases h1 : regs.get rs1 <;> cases h2 : regs.get rs2 <;> (rw [h1, h2] at hA; exact hWs hA)
  | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _ | SRL _ _ _ | SRA _ _ _
  | OR _ _ _ | AND _ _ _ | MUL _ _ _ | MULHU _ _ _ =>
    unfold cryptoSymAluV2 at hA; exact ⟨trivial, hWv2 hA (fun _ _ h => hWs h)⟩
  | JAL _ c =>
    cases c with
    | int64 _ => unfold cryptoSymAluV2 at hA; dsimp only at hA; exact ⟨trivial, hWs (hIf hA)⟩
    | _ => cases hA
  | JALR _ rs1 c =>
    cases c with
    | int64 _ =>
      unfold cryptoSymAluV2 at hA; dsimp only at hA; refine ⟨trivial, ?_⟩
      cases h1 : regs.get rs1 with
      | val _ => rw [h1] at hA; dsimp only at hA; exact hWs (hIf hA)
      | ptr _ _ _ => rw [h1] at hA; cases hA
    | _ => cases hA
  | _ => cases hA

theorem cryptoSymTraceV2W_sound (env : MmioEnv 32) (wmask : Nat → Bool) :
    ∀ (tr : List (BitVec 32 × Nat × Operation)) {cs cs' : CryptoSymStateV2}
      {frame : Mem 32 → Prop} {st : MmioState 32},
      boot0CheckTrace tr → cs.Matches frame st → cs.mem.InSramMask wmask →
      Bao1xMmioMemLayout st.mach.data.dmem → cryptoSymTraceV2W wmask tr cs = some cs' →
      ∃ st', Boot0Steps env tr.length st st' ∧ st'.mmioLog = st.mmioLog ∧
        cs'.Matches frame st' ∧ cs'.mem.InSramMask wmask ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
        (trNoStoreB tr = true → st'.mach.data.dmem = st.mach.data.dmem)
  | [], _, _, _, st, _, hM, hSr, hLay, hRun => by
      unfold cryptoSymTraceV2W at hRun; injection hRun with hEq; subst hEq
      exact ⟨st, .refl _, rfl, hM, hSr, hLay, fun _ => rfl⟩
  | (pc, sz, op) :: rest, ⟨cpc, regs, mem⟩, cs', frame, st, ⟨hDec, hChkR⟩, hM, hSr, hLay, hRun => by
      unfold cryptoSymTraceV2W at hRun; split at hRun
      · rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨hPcEq, hMaskOk⟩; subst hPcEq
        cases h1 : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
        | none => rw [h1] at hRun; cases hRun
        | some cs1 =>
          rw [h1] at hRun
          have hStep1Run : cryptoSymTraceV2 [(cpc, sz, op)] ⟨cpc, regs, mem⟩ = some cs1 := by
            unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte, h1]; rfl
          obtain ⟨st1, hB1, hL1, hM1⟩ :=
            cryptoSymTraceV2_sound env [(cpc, sz, op)] ⟨hDec, trivial⟩ hM hStep1Run
          have hS1 : Boot0Step env st st1 := mmioSteps_one_inv_vr hB1
          obtain ⟨_, hEv1⟩ := mmioStep_execDecoded_vr hM.1 (stepB_of_boot0FetchDecode hDec) hS1
          dsimp only at hEv1
          have hLay1 : cs1.mem.InSramMask wmask ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
              (opNoStoreB op = true → st1.mach.data.dmem = st.mach.data.dmem) := by
            unfold cryptoSymOpV2 at h1
            cases hA : cryptoSymAluV2 sz op ⟨cpc, regs, mem⟩ with
            | some sA =>
              rw [hA] at h1; injection h1 with hE; subst hE
              obtain ⟨hNo, hEqM⟩ := cryptoSymAluV2_mem_eq_vr hA
              have hEqD := evalMmio_noStore_dmem hEv1 hNo
              exact ⟨hEqM ▸ hSr, hEqD ▸ hLay, fun _ => hEqD⟩
            | none =>
              rw [hA] at h1; unfold cryptoSymMemV2 at h1; dsimp only at h1
              have hWs : ∀ {rd v npc},
                  regs.withSet rd v (fun r' => some ⟨npc, r', mem⟩) = some cs1 → cs1.mem = mem :=
                fun h => by rw [cregs_withSet_eq_vr] at h; injection h with he; subst he; rfl
              cases op with
              | LW _ me | LBU _ me | LB _ me =>
                cases me with | mk breg off => cases off with
                | int64 imm =>
                  dsimp only at h1; cases hR : regs.get breg with
                  | val _ => rw [hR] at h1; cases h1
                  | ptr tag _ _ =>
                    rw [hR] at h1; dsimp only at h1; cases hG : mem.get tag with
                    | none => rw [hG] at h1; cases h1
                    | some reg =>
                      rw [hG] at h1; cases reg <;> (try cases h1) <;> (
                        dsimp only at h1; split at h1
                        · have hEqD := evalMmio_noStore_dmem hEv1 trivial
                          exact ⟨hWs h1 ▸ hSr, hEqD ▸ hLay, fun _ => hEqD⟩
                        · cases h1)
                | _ => cases h1
              | SW rs2 me =>
                cases me with | mk breg off => cases off with
                | int64 imm =>
                  dsimp only [opStoreMaskOk] at hMaskOk; dsimp only at h1
                  cases hR : regs.get breg with
                  | val _ => rw [hR] at h1; cases h1
                  | ptr tag base o =>
                    rw [hR] at hMaskOk h1; dsimp only at h1
                    have hAgB := hM.2.1 breg; rw [hR] at hAgB
                    have hAd : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 =
                        base + (o + imm.toBitVec.setWidth 32) := by
                      rw [hAgB.1, RVal.eval, BitVec.add_assoc]
                    cases hG : mem.get tag with
                    | none => rw [hG] at h1; cases h1
                    | some reg =>
                      rw [hG] at h1; have hRegSr := inSramMask_get hSr hMaskOk hG
                      cases reg with
                      | empty | byte _ _ _ | rodata _ _ => cases h1
                      | wordTree _ _ _ _ => cases hRegSr
                      | word b nW w =>
                        dsimp only [CryptoRegionV2.InSramW] at hRegSr; dsimp only at h1
                        have hEqB : base = b := hAgB.2.trans (baseOf_of_get_vr hG)
                        split at h1
                        · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hC
                          unfold withVal1 at h1; cases hV2 : regs.get rs2 <;> (
                            rw [hV2] at h1; dsimp only at h1; rw [cmem_withSet_eq_vr] at h1
                            injection h1 with he; subst he
                            have hSelf : BitVec.ofNat 32 (o + imm.toBitVec.setWidth 32).toNat =
                                o + imm.toBitVec.setWidth 32 :=
                              BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
                            have hSp4 : InSramSpan
                                (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4 := by
                              rw [hAd, hEqB, ← hSelf]; exact inSramSpan_sub_vr hRegSr hC.2
                            exact ⟨inSramMask_set hSr tag (fun _ => hRegSr),
                              evalMmio_store_layout true hEv1 hLay hSp4, fun hf => by cases hf⟩)
                        · cases h1
                | _ => cases h1
              | SB rs2 me =>
                cases me with | mk breg off => cases off with
                | int64 imm =>
                  dsimp only [opStoreMaskOk] at hMaskOk; dsimp only at h1
                  cases hR : regs.get breg with
                  | val _ => rw [hR] at h1; cases h1
                  | ptr tag base o =>
                    rw [hR] at hMaskOk h1; dsimp only at h1
                    have hAgB := hM.2.1 breg; rw [hR] at hAgB
                    have hAd : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 =
                        base + (o + imm.toBitVec.setWidth 32) := by
                      rw [hAgB.1, RVal.eval, BitVec.add_assoc]
                    cases hG : mem.get tag with
                    | none => rw [hG] at h1; cases h1
                    | some reg =>
                      rw [hG] at h1; have hRegSr := inSramMask_get hSr hMaskOk hG
                      cases reg with
                      | empty | word _ _ _ | wordTree _ _ _ _ | rodata _ _ => cases h1
                      | byte b nB bs =>
                        dsimp only [CryptoRegionV2.InSramW] at hRegSr; dsimp only at h1
                        have hEqB : base = b := hAgB.2.trans (baseOf_of_get_vr hG)
                        split at h1
                        · rename_i hC; have hLt := Nat.blt_eq.mp hC
                          unfold withVal1 at h1; cases hV2 : regs.get rs2 <;> (
                            rw [hV2] at h1; dsimp only at h1; rw [cmem_withSet_eq_vr] at h1
                            injection h1 with he; subst he
                            have hSelf : BitVec.ofNat 32 (o + imm.toBitVec.setWidth 32).toNat =
                                o + imm.toBitVec.setWidth 32 :=
                              BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
                            have hSp1 : InSramSpan
                                (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 1 := by
                              rw [hAd, hEqB, ← hSelf]; exact inSramSpan_sub_vr hRegSr (by omega)
                            exact ⟨inSramMask_set hSr tag (fun _ => hRegSr),
                              evalMmio_store_layout false hEv1 hLay hSp1, fun hf => by cases hf⟩)
                        · cases h1
                | _ => cases h1
              | _ => cases h1
          obtain ⟨st2, hB2, hL2, hM2, hSr2, hLay2, hD2⟩ :=
            cryptoSymTraceV2W_sound env wmask rest hChkR hM1 hLay1.1 hLay1.2.1 hRun
          exact ⟨st2, .step hS1 hB2, hL2.trans hL1, hM2, hSr2, hLay2, fun hNs => by
            simp only [trNoStoreB, List.all_cons, Bool.and_eq_true] at hNs
            exact (hD2 hNs.2).trans (hLay1.2.2 hNs.1)⟩
      · cases hRun

theorem symV2W_ckpt {α : Type} (env : MmioEnv 32) (wmask : Nat → Bool)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {cs0 : CryptoSymStateV2} {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hSr : cs0.mem.InSramMask wmask)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W wmask tr cs0).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      cs1.Matches frame st1 ∧ cs1.mem.InSramMask wmask ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
      (trNoStoreB tr = true → st1.mach.data.dmem = st0.mach.data.dmem) ∧ summary cs1 = exp := by
  cases hTr : cryptoSymTraceV2W wmask tr cs0 with
  | none => rw [hTr] at hRun; cases hRun
  | some cs1 =>
    rw [hTr] at hRun; simp only [Option.map_some, Option.some.injEq] at hRun
    obtain ⟨st1, hB, hL, hM, hS, hLa, hD⟩ :=
      cryptoSymTraceV2W_sound env wmask tr hChk hMatch hSr hLay hTr
    exact ⟨cs1, st1, hB, hL, hM, hS, hLa, hD, hRun⟩

/-- Run a pure-ALU (zero-memory-access) trace, preserving `dmem` & `Bao1xMmioMemLayout`. -/
theorem symV2W_alu {α : Type} (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (hNoSt : trNoStoreB tr = true) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {st0 : MmioState 32}
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩ st0.mach.data.regs)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun _ => false) tr
      ⟨pc0, cr0, ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 cs1.pc ∧ cs1.regs.agrees cs1.mem st1.mach.data.regs ∧
      st1.mach.data.dmem = st0.mach.data.dmem ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
      summary cs1 = exp := by
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  have hME : mE.Matches (Eq st0.mach.data.dmem) st0.mach.data.dmem := by
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    dsimp only [mE, CryptoMemV2.asSep, CryptoRegionV2.asSep]
    simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]
  have hSrE : mE.InSramMask (fun _ => false) := inSramMask_empty
  obtain ⟨cs1, st1, hB, hL, ⟨hP, hR, _⟩, _, hLy, hD, hEq⟩ :=
    symV2W_ckpt env (fun _ => false) tr hChk summary exp ⟨hPc, hAg, hME⟩ hSrE hLay hRun
  exact ⟨cs1, st1, hB, hL, hP, hR, hD hNoSt, hLy, hEq⟩

/-- Flat register snapshot returned by `symV2W_alu_snap` / `symV2W_mk1_snap`. -/
structure AluSnap where
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t6 : BitVec 32
  ra : BitVec 32
  sp : BitVec 32
  cal : CalleeRegs

@[expose] def aluSnapOf (cs : CryptoSymStateV2) : AluSnap :=
  { a0 := (cs.regs.get .a0).eval, a1 := (cs.regs.get .a1).eval,
    a2 := (cs.regs.get .a2).eval, a3 := (cs.regs.get .a3).eval, a4 := (cs.regs.get .a4).eval,
    a5 := (cs.regs.get .a5).eval, a6 := (cs.regs.get .a6).eval, a7 := (cs.regs.get .a7).eval,
    t6 := (cs.regs.get .t6).eval, ra := (cs.regs.get .ra).eval, sp := (cs.regs.get .sp).eval,
    cal := getCalleeRegs cs.regs }

@[expose] def rfAluSnap (rf : RegFile 32) : AluSnap :=
  { a0 := rf.X10, a1 := rf.X11, a2 := rf.X12, a3 := rf.X13, a4 := rf.X14,
    a5 := rf.X15, a6 := rf.X16, a7 := rf.X17, t6 := rf.X31, ra := rf.X1, sp := rf.X2,
    cal := rfCalleeRegs rf }

/-- Pure-ALU stepper returning ALL caller/callee regs directly via `AluSnap` and concrete `pc1`. -/
theorem symV2W_alu_snap (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (hNoSt : trNoStoreB tr = true) {pc0 : BitVec 32} {st0 : MmioState 32}
    (pc1 : BitVec 32) (exp : AluSnap) (hPc : st0.mach.pc = pc64 pc0)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun _ => false) tr
      ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
       ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map (fun cs => (cs.pc, aluSnapOf cs)) =
      some (pc1, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ s1.mach.data.dmem = st0.mach.data.dmem ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      s1.mach.data.regs.get .a0 = exp.a0 ∧ s1.mach.data.regs.get .a1 = exp.a1 ∧
      s1.mach.data.regs.get .a2 = exp.a2 ∧ s1.mach.data.regs.get .a3 = exp.a3 ∧
      s1.mach.data.regs.get .a4 = exp.a4 ∧ s1.mach.data.regs.get .a5 = exp.a5 ∧
      s1.mach.data.regs.get .a6 = exp.a6 ∧ s1.mach.data.regs.get .a7 = exp.a7 ∧
      s1.mach.data.regs.get .t6 = exp.t6 ∧ s1.mach.data.regs.get .ra = exp.ra ∧
      s1.mach.data.regs.get .sp = exp.sp ∧ rfCalleeRegs s1.mach.data.regs = exp.cal := by
  obtain ⟨cs1, s1, hB, hL, hP, hR, hD, hLy, hEq⟩ :=
    symV2W_alu env tr hChk hNoSt (fun cs => (cs.pc, aluSnapOf cs)) (pc1, exp) hPc
      (mkCryptoRegsV2_agrees _ _ _ (by simp)) hLay hRun
  simp only [Prod.mk.injEq] at hEq
  exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), hD, hLy,
    (hR .a0).1.trans (congrArg AluSnap.a0 hEq.2), (hR .a1).1.trans (congrArg AluSnap.a1 hEq.2),
    (hR .a2).1.trans (congrArg AluSnap.a2 hEq.2), (hR .a3).1.trans (congrArg AluSnap.a3 hEq.2),
    (hR .a4).1.trans (congrArg AluSnap.a4 hEq.2), (hR .a5).1.trans (congrArg AluSnap.a5 hEq.2),
    (hR .a6).1.trans (congrArg AluSnap.a6 hEq.2), (hR .a7).1.trans (congrArg AluSnap.a7 hEq.2),
    (hR .t6).1.trans (congrArg AluSnap.t6 hEq.2), (hR .ra).1.trans (congrArg AluSnap.ra hEq.2),
    (hR .sp).1.trans (congrArg AluSnap.sp hEq.2), calleeRegs_rf_eq hR (congrArg AluSnap.cal hEq.2)⟩

/-- 1-region SRAM stepper returning ALL caller/callee regs via `AluSnap` + concrete `pc1`. -/
theorem symV2W_mk1_snap (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {r0 r1 : CryptoRegionV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32} (pc1 : BitVec 32) (exp : AluSnap)
    (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees ⟨r0, .empty, .empty, .empty, .empty, .empty⟩ st0.mach.data.regs)
    (hV : r0.Valid) (hM : st0.mach.data.dmem =⋆ r0.asSep ⋆ frame)
    (hSr : r0.InSramW) (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun t => t == 0) tr
      ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => (cs.pc, cs.mem, aluSnapOf cs)) =
      some (pc1, ⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ (s1.mach.data.dmem =⋆ r1.asSep ⋆ frame) ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      s1.mach.data.regs.get .a0 = exp.a0 ∧ s1.mach.data.regs.get .a1 = exp.a1 ∧
      s1.mach.data.regs.get .a2 = exp.a2 ∧ s1.mach.data.regs.get .a3 = exp.a3 ∧
      s1.mach.data.regs.get .a4 = exp.a4 ∧ s1.mach.data.regs.get .a5 = exp.a5 ∧
      s1.mach.data.regs.get .a6 = exp.a6 ∧ s1.mach.data.regs.get .a7 = exp.a7 ∧
      s1.mach.data.regs.get .t6 = exp.t6 ∧ s1.mach.data.regs.get .ra = exp.ra ∧
      s1.mach.data.regs.get .sp = exp.sp ∧ rfCalleeRegs s1.mach.data.regs = exp.cal := by
  obtain ⟨cs1, s1, hB, hL, ⟨hP, hR, hMe⟩, _, hLy, _, hEq⟩ :=
    symV2W_ckpt env (fun t => t == 0) tr hChk
      (cs0 := ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      (fun cs => (cs.pc, cs.mem, aluSnapOf cs))
      (pc1, ⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)
      ⟨hPc, hAg, cryptoMemV2_mk1_matches hV hM⟩ (inSramMask_mk0 hSr) hLay hRun
  simp only [Prod.mk.injEq] at hEq
  exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1),
    (cryptoMemV2_mk1_unmatch (hEq.2.1 ▸ hMe)).2, hLy,
    (hR .a0).1.trans (congrArg AluSnap.a0 hEq.2.2), (hR .a1).1.trans (congrArg AluSnap.a1 hEq.2.2),
    (hR .a2).1.trans (congrArg AluSnap.a2 hEq.2.2), (hR .a3).1.trans (congrArg AluSnap.a3 hEq.2.2),
    (hR .a4).1.trans (congrArg AluSnap.a4 hEq.2.2), (hR .a5).1.trans (congrArg AluSnap.a5 hEq.2.2),
    (hR .a6).1.trans (congrArg AluSnap.a6 hEq.2.2), (hR .a7).1.trans (congrArg AluSnap.a7 hEq.2.2),
    (hR .t6).1.trans (congrArg AluSnap.t6 hEq.2.2), (hR .ra).1.trans (congrArg AluSnap.ra hEq.2.2),
    (hR .sp).1.trans (congrArg AluSnap.sp hEq.2.2),
    calleeRegs_rf_eq hR (congrArg AluSnap.cal hEq.2.2)⟩

private theorem i64_zero_bv32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl

theorem symV2_sb0_byte_vr (sz : Nat) (rs2 breg : Reg) (cpc base v : BitVec 32)
    (tag nBytes : Nat) (bytes : Nat → UInt8) (off : BitVec 32) (regs : CryptoRegsV2)
    (mem : CryptoMemV2) (hB : regs.get breg = .ptr tag base off) (hV : regs.get rs2 = .val v)
    (hG : mem.get tag = some (.byte base nBytes bytes)) (hBnd : off.toNat < nBytes) :
    cryptoSymOpV2 sz (.SB rs2 ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz, regs,
        mem.set tag (.byte base nBytes
          (fun j => if j == off.toNat then UInt8.ofBitVec (v.setWidth 8) else bytes j))⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  simp only [hB, hV, hG, i64_zero_bv32, BitVec.add_zero, Nat.blt_eq.mpr hBnd, ↓reduceIte,
             withVal1, cmem_withSet_eq_vr]

theorem symV2_lbu0_byte_vr (sz : Nat) (rd breg : Reg) (cpc base : BitVec 32)
    (tag nBytes : Nat) (bytes : Nat → UInt8) (off : BitVec 32) (regs : CryptoRegsV2)
    (mem : CryptoMemV2) (hB : regs.get breg = .ptr tag base off)
    (hG : mem.get tag = some (.byte base nBytes bytes)) (hBnd : off.toNat < nBytes) :
    cryptoSymOpV2 sz (.LBU rd ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz,
        regs.set rd (.val ((bytes off.toNat).toBitVec.zeroExtend 32)), mem⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  simp only [hB, hG, i64_zero_bv32, BitVec.add_zero, Nat.blt_eq.mpr hBnd, ↓reduceIte,
             cregs_withSet_eq_vr]

theorem symV2_sw0_word_vr (sz : Nat) (rs2 breg : Reg) (cpc base v : BitVec 32)
    (tag nWords : Nat) (words : Nat → BitVec 32) (off : BitVec 32) (regs : CryptoRegsV2)
    (mem : CryptoMemV2) (hB : regs.get breg = .ptr tag base off) (hV : regs.get rs2 = .val v)
    (hG : mem.get tag = some (.word base nWords words))
    (hAl : off.toNat % 4 = 0) (hBnd : off.toNat + 4 ≤ 4 * nWords) :
    cryptoSymOpV2 sz (.SW rs2 ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz, regs,
        mem.set tag (.word base nWords
          (fun j => if j == off.toNat / 4 then v else words j))⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  simp only [hB, hV, hG, i64_zero_bv32, BitVec.add_zero, hAl, beq_self_eq_true, Bool.true_and,
             Nat.ble_eq.mpr hBnd, ↓reduceIte, withVal1, cmem_withSet_eq_vr]

theorem symV2_lw0_word_vr (sz : Nat) (rd breg : Reg) (cpc base : BitVec 32)
    (tag nWords : Nat) (words : Nat → BitVec 32) (off : BitVec 32) (regs : CryptoRegsV2)
    (mem : CryptoMemV2) (hB : regs.get breg = .ptr tag base off)
    (hG : mem.get tag = some (.word base nWords words))
    (hAl : off.toNat % 4 = 0) (hBnd : off.toNat + 4 ≤ 4 * nWords) :
    cryptoSymOpV2 sz (.LW rd ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz, regs.set rd (.val (words (off.toNat / 4))), mem⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  simp only [hB, hG, i64_zero_bv32, BitVec.add_zero, hAl, beq_self_eq_true, Bool.true_and,
             Nat.ble_eq.mpr hBnd, ↓reduceIte, cregs_withSet_eq_vr]

/-! ## 3. Single-Step M0 MMIO `.SW` & Layout-Preserving `.SH` (`0x6001_3f72`) -/

/-- Single-step M0/M1 MMIO word store (emits `.write addr val 32`, leaves `dmem` intact). -/
theorem boot0Step_m0_sw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val) (hAl : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    Boot0Step env st (mkNextState env st st.mach.data.regs st.mach.data.dmem
      (pc + BitVec.ofNat 32 sz) (.write addr val 32 :: st.mmioLog)) := by
  apply boot0Step_of_eval hPc hDec; intro uCause
  have hNone := hLayout.1 addr hAp 4 (by decide)
  unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hNone, hVal]
  dsimp only [evalEffectsMmio]
  have hZ : val.zeroExtend 32 = val := BitVec.setWidth_eq _
  rw [pc64_add_nat, BitVec.setWidth_eq, hZ]

private theorem dec_mc_lh_3f6c_vr :
    boot0FetchDecode 0x60013f6c#32 = some (4, ⟨.LH .a5 ⟨.a5, .int64 0⟩⟩) := by decide

private theorem dec_mc_sh_3f72_vr :
    boot0FetchDecode 0x60013f72#32 = some (4, ⟨.SH .a5 ⟨.a6, .int64 0⟩⟩) := by decide

/-- Pure-M2 single-step `.LH a5, 0(a5)` at `0x6001_3f6c`. -/
theorem boot0Step_lh_3f6c (env : MmioEnv 32) {st : MmioState 32}
    {addr : BitVec 32} {b0 b1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f6c#32)
    (hA5 : st.mach.data.regs.get .a5 = addr) (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([b0, b1].At addr)) ⋆ rest) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f70#32 ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set .a5
        ((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32) := by
  let v32 : BitVec 32 := (BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32
  have hLoad := Mem.loadInt_sep [b0, b1] addr 2 rest st.mach.data.dmem hMem rfl (by decide)
  have hStep : Boot0Step env st (mkNextState env st (st.mach.data.regs.set .a5 v32)
      st.mach.data.dmem 0x60013f70#32 st.mmioLog) := by
    apply boot0Step_of_eval hPc dec_mc_lh_3f6c_vr; intro uCause
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval
      MachineData.load MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
      MemWidth.bytes, MemWidth.bits, bao1xCfg]
    have hAd : st.mach.data.regs.get .a5 + (0 : Int64).toBitVec.setWidth 32 = addr := by
      rw [hA5]; exact BitVec.add_zero addr
    simp only [hAd, isAligned_w16_of_mod2 hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl), hLoad]
    dsimp only [evalEffectsMmio]; rw [pc64_add_nat]; rfl
  exact ⟨_, hStep, rfl, rfl, rfl, rfl⟩

/-- Pure-M2 single-step `.SH a5, 0(a6)` at `0x6001_3f72`. -/
theorem boot0Step_sh_3f72 (env : MmioEnv 32) {st : MmioState 32}
    {addr val : BitVec 32} {o0 o1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f72#32)
    (hA6 : st.mach.data.regs.get .a6 = addr) (hA5 : st.mach.data.regs.get .a5 = val)
    (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([o0, o1].At addr)) ⋆ rest) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f76#32 ∧ st'.mach.data.regs = st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (Eq ((Int.toBytes 2 (val.setWidth 16).toInt).At addr)) ⋆ rest) := by
  have hLoad := Mem.loadInt_sep [o0, o1] addr 2 rest st.mach.data.dmem hMem rfl (by decide)
  have hSt := Mem.storeInt_sep addr 2 [o0, o1] rest st.mach.data.dmem ⟨hMem, rfl⟩
    (val.setWidth 16).toInt
  have hStep : Boot0Step env st (mkNextState env st st.mach.data.regs
      (Mem.storeInt st.mach.data.dmem addr 2 (val.setWidth 16).toInt)
      0x60013f76#32 st.mmioLog) := by
    apply boot0Step_of_eval hPc dec_mc_sh_3f72_vr; intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
      bao1xCfg, MemWidth.bytes]
    have hAd : st.mach.data.regs.get .a6 + (0 : Int64).toBitVec.setWidth 32 = addr := by
      rw [hA6]; exact BitVec.add_zero addr
    simp only [hAd, isAligned_w16_of_mod2 hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hLoad, hA5]
    dsimp only [evalEffectsMmio]; rw [pc64_add_nat]; rfl
  exact ⟨_, hStep, rfl, rfl, rfl, hSt⟩

/-- Single-step `.SH a5, 0(a6)` at `0x6001_3f72` preserving `Bao1xMmioMemLayout`. -/
theorem boot0Step_sh_3f72_layout (env : MmioEnv 32) {st : MmioState 32}
    {addr val : BitVec 32} {o0 o1 : UInt8} {rest : Mem 32 → Prop}
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem) (hSpan : InSramSpan addr 2)
    (hPc : st.mach.pc = pc64 0x60013f72#32)
    (hA6 : st.mach.data.regs.get .a6 = addr) (hA5 : st.mach.data.regs.get .a5 = val)
    (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([o0, o1].At addr)) ⋆ rest) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f76#32 ∧ st'.mach.data.regs = st.mach.data.regs ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (Eq ((Int.toBytes 2 (val.setWidth 16).toInt).At addr)) ⋆ rest) := by
  have hLoad := Mem.loadInt_sep [o0, o1] addr 2 rest st.mach.data.dmem hMem rfl (by decide)
  have hSt := Mem.storeInt_sep addr 2 [o0, o1] rest st.mach.data.dmem ⟨hMem, rfl⟩
    (val.setWidth 16).toInt
  have hStep : Boot0Step env st (mkNextState env st st.mach.data.regs
      (Mem.storeInt st.mach.data.dmem addr 2 (val.setWidth 16).toInt)
      0x60013f76#32 st.mmioLog) := by
    apply boot0Step_of_eval hPc dec_mc_sh_3f72_vr; intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
      bao1xCfg, MemWidth.bytes]
    have hAd : st.mach.data.regs.get .a6 + (0 : Int64).toBitVec.setWidth 32 = addr := by
      rw [hA6]; exact BitVec.add_zero addr
    simp only [hAd, isAligned_w16_of_mod2 hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hLoad, hA5]
    dsimp only [evalEffectsMmio]; rw [pc64_add_nat]; rfl
  exact ⟨_, hStep, rfl, rfl, rfl, sram_storeInt_preserves_layout hLay hSpan _, hSt⟩

theorem boot0Loop_iter_vr {env : MmioEnv 32} {n : Nat} {Inv : Nat → MmioState 32 → Prop}
    (hStep : ∀ i s, Inv i s → i < n → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s') :
    ∀ m i s, i + m ≤ n → Inv i s → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + m) s'
  | 0, _, s, _, hi => ⟨0, s, .refl _, hi⟩
  | m + 1, i, s, hm, hi => by
      obtain ⟨k1, s1, h1, hI1⟩ := hStep i s hi (by omega)
      obtain ⟨k2, s2, h2, hI2⟩ := boot0Loop_iter_vr hStep m (i + 1) s1 (by omega) hI1
      rw [show i + 1 + m = i + (m + 1) by omega] at hI2; exact ⟨k1 + k2, s2, h1.trans h2, hI2⟩

/-! ## 4. Zero-Assumption General `memset(_, 0, n)` (`0x6001_3dfc`, ALL Alignments & Lengths) -/

private abbrev MbTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_ms_p1 : MbTrace := [(0x60013dfc#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_ms_p2 : MbTrace := [
  (0x60013e02#32, 4, .SUB .a3 .x0 .a0), (0x60013e06#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e0a#32, 4, .ADD .a4 .a0 .a6)]
private noncomputable def tr_ms_hpre : MbTrace := [
  (0x60013e12#32, 2, .ADD .a5 .x0 .a6), (0x60013e14#32, 2, .ADD .a3 .x0 .a0)]
private noncomputable def tr_ms_hsb : MbTrace := [(0x60013e16#32, 4, .SB .a1 ⟨.a3, .int64 0⟩)]
private noncomputable def tr_ms_hinc : MbTrace := [
  (0x60013e1a#32, 2, .ADDI .a5 .a5 (.int64 (-1))), (0x60013e1c#32, 2, .ADDI .a3 .a3 (.int64 1))]
private noncomputable def tr_ms_p3 : MbTrace := [
  (0x60013e20#32, 4, .SUB .a2 .a2 .a6), (0x60013e24#32, 4, .ANDI .a3 .a2 (.int64 (-4))),
  (0x60013e28#32, 2, .ADD .a3 .a3 .a4)]
private noncomputable def tr_ms_p4 : MbTrace := [
  (0x60013e2e#32, 4, .ANDI .a6 .a1 (.int64 255)), (0x60013e32#32, 4, .LUI .a5 (.int64 4112)),
  (0x60013e36#32, 4, .ADDI .a5 .a5 (.int64 257)), (0x60013e3a#32, 4, .MUL .a5 .a6 .a5)]
private noncomputable def tr_ms_wsw : MbTrace := [(0x60013e3e#32, 2, .SW .a5 ⟨.a4, .int64 0⟩)]
private noncomputable def tr_ms_winc : MbTrace := [(0x60013e40#32, 2, .ADDI .a4 .a4 (.int64 4))]
private noncomputable def tr_ms_ep : MbTrace := [
  (0x60013e46#32, 2, .ANDI .a2 .a2 (.int64 3)), (0x60013e48#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_ms_tsb : MbTrace := [(0x60013e50#32, 4, .SB .a1 ⟨.a3, .int64 0⟩)]
private noncomputable def tr_ms_tinc : MbTrace := [
  (0x60013e54#32, 2, .ADDI .a2 .a2 (.int64 (-1))), (0x60013e56#32, 2, .ADDI .a3 .a3 (.int64 1))]
private noncomputable def tr_ms_lt16 : MbTrace := [
  (0x60013e5c#32, 2, .ADD .a3 .x0 .a0), (0x60013e5e#32, 4, .ADD .a4 .a0 .a2)]
private noncomputable def tr_ms_jmp : MbTrace := [(0x60013e66#32, 2, .JAL .x0 (.int64 (-12)))]

private theorem chk_ms_tr1 :
    boot0CheckTrace tr_ms_p1 ∧ boot0CheckTrace tr_ms_p2 ∧ boot0CheckTrace tr_ms_hpre ∧
    boot0CheckTrace tr_ms_hsb ∧ boot0CheckTrace tr_ms_hinc ∧ boot0CheckTrace tr_ms_p3 ∧
    boot0CheckTrace tr_ms_p4 := by decide

private theorem chk_ms_tr2 :
    boot0CheckTrace tr_ms_wsw ∧ boot0CheckTrace tr_ms_winc ∧ boot0CheckTrace tr_ms_ep ∧
    boot0CheckTrace tr_ms_tsb ∧ boot0CheckTrace tr_ms_tinc ∧ boot0CheckTrace tr_ms_lt16 ∧
    boot0CheckTrace tr_ms_jmp := by decide

private theorem chk_ms_br :
    boot0FetchDecode 0x60013dfe#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 94)⟩) ∧
    boot0FetchDecode 0x60013e0e#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 18)⟩) ∧
    boot0FetchDecode 0x60013e1e#32 = some (2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩) ∧
    boot0FetchDecode 0x60013e2a#32 = some (4, ⟨.BGEU .a4 .a3 (.int64 28)⟩) ∧
    boot0FetchDecode 0x60013e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x60013e4c#32 = some (4, ⟨.BGEU .a3 .a4 (.int64 14)⟩) ∧
    boot0FetchDecode 0x60013e58#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    boot0FetchDecode 0x60013e5a#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    boot0FetchDecode 0x60013e62#32 = some (4, ⟨.BLTU .a0 .a4 (.int64 (-18))⟩) := by decide

private theorem ms_head_loop (env : MmioEnv 32) {base : BitVec 32} {m : Nat}
    {b0 : Nat → UInt8} {fr : Mem 32 → Prop} {cal : CalleeRegs} {ra a2v a4v a6v : BitVec 32}
    {st : MmioState 32} (hPos : 0 < m) (hSr : InSramSpan base m)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x60013e16#32)
    (hA1 : st.mach.data.regs.get .a1 = 0#32) (hA2 : st.mach.data.regs.get .a2 = a2v)
    (hA3 : st.mach.data.regs.get .a3 = base) (hA4 : st.mach.data.regs.get .a4 = a4v)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 m)
    (hA6 : st.mach.data.regs.get .a6 = a6v) (hRa : st.mach.data.regs.get .ra = ra)
    (hCal : rfCalleeRegs st.mach.data.regs = cal)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte base m b0).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013e20#32 ∧ st'.mach.data.regs.get .a1 = 0#32 ∧
      st'.mach.data.regs.get .a2 = a2v ∧ st'.mach.data.regs.get .a4 = a4v ∧
      st'.mach.data.regs.get .a6 = a6v ∧ st'.mach.data.regs.get .ra = ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = cal ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (fun _ => 0)).asSep ⋆ fr) := by
  have hT1 := chk_ms_tr1; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr; let sp0 := st.mach.data.regs.get .sp
  let curB (i : Nat) : Nat → UInt8 := fun j => if j < i then 0 else b0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ m ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < m then 0x60013e16#32 else 0x60013e20#32) ∧
    s.mach.data.regs.get .a1 = 0#32 ∧ s.mach.data.regs.get .a2 = a2v ∧
    s.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i ∧ s.mach.data.regs.get .a4 = a4v ∧
    s.mach.data.regs.get .a5 = BitVec.ofNat 32 (m - i) ∧ s.mach.data.regs.get .a6 = a6v ∧
    s.mach.data.regs.get .ra = ra ∧ s.mach.data.regs.get .sp = sp0 ∧
    rfCalleeRegs s.mach.data.regs = cal ∧ Bao1xMmioMemLayout s.mach.data.dmem ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB i)).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < m → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, h4, h5, h6, hR, hSpI, hC, hLy, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let ms0 : CryptoMemV2 := ⟨.byte base m (curB i), .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 s.mach.data.regs
      [(.a1, .val 0#32), (.a3, .ptr 0 base (BitVec.ofNat 32 i))]
    have hAg0 : rs0.agrees ms0 s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, h1, trivial⟩
      · exact ⟨by simp, h3, rfl⟩
    have hOffNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have hSb := symV2_sb0_byte_vr 4 .a1 .a3 0x60013e16#32 base 0#32 0 m (curB i)
      (BitVec.ofNat 32 i) rs0 ms0 rfl rfl rfl (by omega)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_ms_hsb ⟨0x60013e16#32, rs0, ms0⟩ =
        some ⟨0x60013e1a#32, rs0,
          ms0.set 0 (.byte base m (fun j => if j == i then 0 else curB i j))⟩ := by
      unfold tr_ms_hsb cryptoSymTraceV2W
      simp only [beq_self_eq_true, Bool.true_and, opStoreMaskOk, hSb]
      rw [hOffNat]; rfl
    have hM0 : ms0.Matches fr s.mach.data.dmem := cryptoMemV2_mk1_matches (Nat.le_of_lt hNW) hM
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
    obtain ⟨sa, hBa, hLa, ⟨hPa, hRa', hMa⟩, _, hLya, _⟩ :=
      cryptoSymTraceV2W_sound env (fun t => t == 0) tr_ms_hsb hT1.2.2.2.1
        ⟨hP, hAg0, hM0⟩ hSr0 hLy hRun1
    let rfa := sa.mach.data.regs
    obtain ⟨s1, hB1, hL1, hP1, hD1, hLy1, _, h1_1, h2_1, h3_1, h4_1, h5_1, h6_1, _, _, hR_1,
      hSp_1, hC_1⟩ :=
      symV2W_alu_snap env tr_ms_hinc hT1.2.2.2.2.1 rfl 0x60013e1e#32
        { rfAluSnap rfa with
          a3 := rfa.X13 + 1#32, a5 := rfa.X15 + (-1 : Int64).toBitVec.setWidth 32 } hPa hLya rfl
    have hSub : BitVec.ofNat 32 (m - i) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (m - (i + 1)) := by
      have hm1 : m - i = m - (i + 1) + 1 := by omega
      rw [hm1]; exact bv32_add_neg1_succ (m - (i + 1))
    obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bne env hP1 hBr.2.2.1 (by decide)
    have hSa5 : sa.mach.data.regs.get .a5 = s.mach.data.regs.get .a5 := (hRa' .a5).1
    have hSa3 : sa.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i := (hRa' .a3).1
    have hA5_1 : s1.mach.data.regs.get .a5 = BitVec.ofNat 32 (m - (i + 1)) := by
      rw [h5_1]; change sa.mach.data.regs.get .a5 + _ = _; rw [hSa5, h5]; exact hSub
    have hA3_1 : s1.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (i + 1) := by
      rw [h3_1]; change sa.mach.data.regs.get .a3 + 1#32 = _
      rw [hSa3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hZero : s1.mach.data.regs.get .x0 = 0#32 := rfl
    have hP2' : s2.mach.pc = pc64 (if i + 1 < m then 0x60013e16#32 else 0x60013e20#32) := by
      rw [hP2, hA5_1, hZero]
      by_cases hlt : i + 1 < m
      · have hNe : (BitVec.ofNat 32 (m - (i + 1)) != 0#32) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl,
              Nat.mod_eq_of_lt (by omega : m - (i + 1) < 2 ^ 32)] at this; omega
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := by omega
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB (i + 1))).asSep ⋆ fr := by
      rw [hD2, hD1]
      have hU := (cryptoMemV2_mk1_unmatch hMa).2
      rw [byteRegionV2_congr base m (fun j => if j == i then 0 else curB i j) (curB (i + 1))
        (fun j _ => by
          dsimp only [curB]; by_cases hj : j = i <;> simp [hj] <;>
            (by_cases hlt : j < i <;> simp [hlt, show j < i + 1 ↔ j < i by omega]))] at hU
      exact hU
    have hCal2 : rfCalleeRegs s2.mach.data.regs = cal := by
      rw [hR2]; exact hC_1.trans ((calleeRegs_rf_eq hRa' rfl).trans hC)
    refine ⟨_, s2, (hBa.trans hB1).trans (boot0Steps_one hS2), by omega,
      hL2.trans (hL1.trans (hLa.trans hL)), hP2',
      by rw [hR2]; exact h1_1.trans (hRa' .a1).1,
      by rw [hR2]; exact h2_1.trans ((hRa' .a2).1.trans h2),
      by rw [hR2]; exact hA3_1,
      by rw [hR2]; exact h4_1.trans ((hRa' .a4).1.trans h4),
      by rw [hR2]; exact hA5_1,
      by rw [hR2]; exact h6_1.trans ((hRa' .a6).1.trans h6),
      by rw [hR2]; exact hR_1.trans ((hRa' .ra).1.trans hR),
      by rw [hR2]; exact hSp_1.trans ((hRa' .sp).1.trans hSpI), hCal2, hD2 ▸ hLy1, hM2⟩
  obtain ⟨k, sEnd, hB, _, hL, hP, h1, h2, _, h4, _, h6, hR, hSpE, hC, hLyE, hME⟩ :=
    boot0Loop_iter_vr hStep m 0 st (by omega)
      ⟨by omega, rfl, by simp [hPos, hPc], hA1, hA2, by rw [hA3]; exact (BitVec.add_zero _).symm,
       hA4, hA5, hA6, hRa, rfl, hCal, hLay, by
         rw [byteRegionV2_congr base m (curB 0) b0 (fun j _ => by dsimp only [curB]; simp)]
         exact hMem⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr base m (curB m) (fun _ => 0)
    (fun j hj => by dsimp only [curB]; simp [hj])] at hME
  exact ⟨k, sEnd, hB, hL, hP, h1, h2, h4, h6, hR, hSpE, hC, hLyE, hME⟩

private theorem ms_tail_loop (env : MmioEnv 32) {base : BitVec 32} {m : Nat}
    {b0 : Nat → UInt8} {fr : Mem 32 → Prop} {cal : CalleeRegs} {ra : BitVec 32}
    {st : MmioState 32} (hPos : 0 < m) (hSr : InSramSpan base m)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x60013e50#32)
    (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 m)
    (hA3 : st.mach.data.regs.get .a3 = base) (hRa : st.mach.data.regs.get .ra = ra)
    (hCal : rfCalleeRegs st.mach.data.regs = cal)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte base m b0).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013e5a#32 ∧ st'.mach.data.regs.get .ra = ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = cal ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (fun _ => 0)).asSep ⋆ fr) := by
  have hT2 := chk_ms_tr2; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr; let sp0 := st.mach.data.regs.get .sp
  let curB (i : Nat) : Nat → UInt8 := fun j => if j < i then 0 else b0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ m ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < m then 0x60013e50#32 else 0x60013e5a#32) ∧
    s.mach.data.regs.get .a1 = 0#32 ∧ s.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - i) ∧
    s.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i ∧ s.mach.data.regs.get .ra = ra ∧
    s.mach.data.regs.get .sp = sp0 ∧ rfCalleeRegs s.mach.data.regs = cal ∧
    Bao1xMmioMemLayout s.mach.data.dmem ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB i)).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < m → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, hR, hSpI, hC, hLy, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let ms0 : CryptoMemV2 := ⟨.byte base m (curB i), .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 s.mach.data.regs
      [(.a1, .val 0#32), (.a3, .ptr 0 base (BitVec.ofNat 32 i))]
    have hAg0 : rs0.agrees ms0 s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, h1, trivial⟩
      · exact ⟨by simp, h3, rfl⟩
    have hOffNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have hSb := symV2_sb0_byte_vr 4 .a1 .a3 0x60013e50#32 base 0#32 0 m (curB i)
      (BitVec.ofNat 32 i) rs0 ms0 rfl rfl rfl (by omega)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_ms_tsb ⟨0x60013e50#32, rs0, ms0⟩ =
        some ⟨0x60013e54#32, rs0,
          ms0.set 0 (.byte base m (fun j => if j == i then 0 else curB i j))⟩ := by
      unfold tr_ms_tsb cryptoSymTraceV2W
      simp only [beq_self_eq_true, Bool.true_and, opStoreMaskOk, hSb]
      rw [hOffNat]; rfl
    have hM0 : ms0.Matches fr s.mach.data.dmem := cryptoMemV2_mk1_matches (Nat.le_of_lt hNW) hM
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
    obtain ⟨sa, hBa, hLa, ⟨hPa, hRa', hMa⟩, _, hLya, _⟩ :=
      cryptoSymTraceV2W_sound env (fun t => t == 0) tr_ms_tsb hT2.2.2.2.1
        ⟨hP, hAg0, hM0⟩ hSr0 hLy hRun1
    let rfa := sa.mach.data.regs
    obtain ⟨s1, hB1, hL1, hP1, hD1, hLy1, _, h1_1, h2_1, h3_1, _, _, _, _, _, hR_1, hSp_1, hC_1⟩ :=
      symV2W_alu_snap env tr_ms_tinc hT2.2.2.2.2.1 rfl 0x60013e58#32
        { rfAluSnap rfa with
          a2 := rfa.X12 + (-1 : Int64).toBitVec.setWidth 32, a3 := rfa.X13 + 1#32 } hPa hLya rfl
    have hSub : BitVec.ofNat 32 (m - i) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (m - (i + 1)) := by
      have hm1 : m - i = m - (i + 1) + 1 := by omega
      rw [hm1]; exact bv32_add_neg1_succ (m - (i + 1))
    obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ :=
      boot0Step_bne env hP1 hBr.2.2.2.2.2.2.1 (by decide)
    have hSa2 : sa.mach.data.regs.get .a2 = s.mach.data.regs.get .a2 := (hRa' .a2).1
    have hSa3 : sa.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i := (hRa' .a3).1
    have hA2_1 : s1.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - (i + 1)) := by
      rw [h2_1]; change sa.mach.data.regs.get .a2 + _ = _; rw [hSa2, h2]; exact hSub
    have hA3_1 : s1.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (i + 1) := by
      rw [h3_1]; change sa.mach.data.regs.get .a3 + 1#32 = _
      rw [hSa3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hZero : s1.mach.data.regs.get .x0 = 0#32 := rfl
    have hP2' : s2.mach.pc = pc64 (if i + 1 < m then 0x60013e50#32 else 0x60013e5a#32) := by
      rw [hP2, hA2_1, hZero]
      by_cases hlt : i + 1 < m
      · have hNe : (BitVec.ofNat 32 (m - (i + 1)) != 0#32) = true := by
          simp only [bne_iff_ne, ne_eq]; intro heq
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl,
              Nat.mod_eq_of_lt (by omega : m - (i + 1) < 2 ^ 32)] at this; omega
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := by omega
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB (i + 1))).asSep ⋆ fr := by
      rw [hD2, hD1]; have hU := (cryptoMemV2_mk1_unmatch hMa).2
      rw [byteRegionV2_congr base m (fun j => if j == i then 0 else curB i j) (curB (i + 1))
        (fun j _ => by
          dsimp only [curB]; by_cases hj : j = i <;> simp [hj] <;>
            (by_cases hlt : j < i <;> simp [hlt, show j < i + 1 ↔ j < i by omega]))] at hU
      exact hU
    refine ⟨_, s2, (hBa.trans hB1).trans (boot0Steps_one hS2), by omega,
      hL2.trans (hL1.trans (hLa.trans hL)), hP2',
      by rw [hR2]; exact h1_1.trans (hRa' .a1).1, by rw [hR2]; exact hA2_1,
      by rw [hR2]; exact hA3_1,
      by rw [hR2]; exact hR_1.trans ((hRa' .ra).1.trans hR),
      by rw [hR2]; exact hSp_1.trans ((hRa' .sp).1.trans hSpI),
      by rw [hR2]; exact hC_1.trans ((calleeRegs_rf_eq hRa' rfl).trans hC),
      hD2 ▸ hLy1, hM2⟩
  obtain ⟨k, sEnd, hB, _, hL, hP, _, _, _, hR, hSpE, hC, hLyE, hME⟩ :=
    boot0Loop_iter_vr hStep m 0 st (by omega)
      ⟨by omega, rfl, by simp [hPos, hPc], hA1, hA2, by rw [hA3]; exact (BitVec.add_zero _).symm,
       hRa, rfl, hCal, hLay, by
         rw [byteRegionV2_congr base m (curB 0) b0 (fun j _ => by dsimp only [curB]; simp)]
         exact hMem⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr base m (curB m) (fun _ => 0)
    (fun j hj => by dsimp only [curB]; simp [hj])] at hME
  exact ⟨k, sEnd, hB, hL, hP, hR, hSpE, hC, hLyE, hME⟩

private theorem ms_word_loop (env : MmioEnv 32) {base : BitVec 32} {nW : Nat}
    {w0 : Nat → BitVec 32} {fr : Mem 32 → Prop} {cal : CalleeRegs} {ra a2v : BitVec 32}
    {st : MmioState 32} (hPos : 0 < nW) (hAl : base.toNat % 4 = 0)
    (hSr : InSramSpan base (4 * nW)) (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x60013e3e#32)
    (hA1 : st.mach.data.regs.get .a1 = 0#32) (hA2 : st.mach.data.regs.get .a2 = a2v)
    (hA3 : st.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (4 * nW))
    (hA4 : st.mach.data.regs.get .a4 = base) (hA5 : st.mach.data.regs.get .a5 = 0#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hCal : rfCalleeRegs st.mach.data.regs = cal)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word base nW w0).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013e46#32 ∧ st'.mach.data.regs.get .a1 = 0#32 ∧
      st'.mach.data.regs.get .a2 = a2v ∧
      st'.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .ra = ra ∧ st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = cal ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word base nW (fun _ => 0#32)).asSep ⋆ fr) := by
  have hT2 := chk_ms_tr2; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr; let sp0 := st.mach.data.regs.get .sp
  let endP := base + BitVec.ofNat 32 (4 * nW)
  let curW (i : Nat) : Nat → BitVec 32 := fun j => if j < i then 0#32 else w0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ nW ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < nW then 0x60013e3e#32 else 0x60013e46#32) ∧
    s.mach.data.regs.get .a1 = 0#32 ∧ s.mach.data.regs.get .a2 = a2v ∧
    s.mach.data.regs.get .a3 = endP ∧ s.mach.data.regs.get .a4 = base + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .a5 = 0#32 ∧ s.mach.data.regs.get .ra = ra ∧
    s.mach.data.regs.get .sp = sp0 ∧ rfCalleeRegs s.mach.data.regs = cal ∧
    Bao1xMmioMemLayout s.mach.data.dmem ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.word base nW (curW i)).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < nW → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, h4, h5, hR, hSpI, hC, hLy, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let ms0 : CryptoMemV2 := ⟨.word base nW (curW i), .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 s.mach.data.regs
      [(.a4, .ptr 0 base (BitVec.ofNat 32 (4 * i))), (.a5, .val 0#32)]
    have hAg0 : rs0.agrees ms0 s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, h4, rfl⟩
      · exact ⟨by simp, h5, trivial⟩
    have hOffNat : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i := Nat.mod_eq_of_lt (by omega)
    have hSw := symV2_sw0_word_vr 2 .a5 .a4 0x60013e3e#32 base 0#32 0 nW (curW i)
      (BitVec.ofNat 32 (4 * i)) rs0 ms0 rfl rfl rfl (by omega) (by omega)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_ms_wsw ⟨0x60013e3e#32, rs0, ms0⟩ =
        some ⟨0x60013e40#32, rs0,
          ms0.set 0 (.word base nW (fun j => if j == i then 0#32 else curW i j))⟩ := by
      unfold tr_ms_wsw cryptoSymTraceV2W
      simp only [beq_self_eq_true, Bool.true_and, opStoreMaskOk, hSw]
      rw [hOffNat, show 4 * i / 4 = i by omega]; rfl
    have hM0 : ms0.Matches fr s.mach.data.dmem :=
      cryptoMemV2_mk1_matches ⟨hAl, Nat.le_of_lt hNW⟩ hM
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
    obtain ⟨sa, hBa, hLa, ⟨hPa, hRa', hMa⟩, _, hLya, _⟩ :=
      cryptoSymTraceV2W_sound env (fun t => t == 0) tr_ms_wsw hT2.1
        ⟨hP, hAg0, hM0⟩ hSr0 hLy hRun1
    let rfa := sa.mach.data.regs
    obtain ⟨s1, hB1, hL1, hP1, hD1, hLy1, _, h1_1, h2_1, h3_1, h4_1, h5_1, _, _, _, hR_1,
      hSp_1, hC_1⟩ :=
      symV2W_alu_snap env tr_ms_winc hT2.2.1 rfl 0x60013e42#32
        { rfAluSnap rfa with a4 := rfa.X14 + 4#32 } hPa hLya rfl
    have hSa4 : sa.mach.data.regs.get .a4 = base + BitVec.ofNat 32 (4 * i) := (hRa' .a4).1
    have hA4_1 : s1.mach.data.regs.get .a4 = base + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [h4_1]; change sa.mach.data.regs.get .a4 + 4#32 = _
      rw [hSa4, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA3_1 : s1.mach.data.regs.get .a3 = endP := h3_1.trans ((hRa' .a3).1.trans h3)
    obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bltu env hP1 hBr.2.2.2.2.1 (by decide)
    have hUlt : (s1.mach.data.regs.get .a4).ult (s1.mach.data.regs.get .a3) =
        decide (i + 1 < nW) := by
      rw [hA4_1, hA3_1, BitVec.ult_eq_decide]
      rw [bv32_add_ofNat_toNat_vr (by omega), bv32_add_ofNat_toNat_vr (by omega)]
      by_cases hlt : i + 1 < nW
      · simp [hlt, show base.toNat + 4 * (i + 1) < base.toNat + 4 * nW by omega]
      · simp [hlt, show ¬(base.toNat + 4 * (i + 1) < base.toNat + 4 * nW) by omega]
    have hP2' : s2.mach.pc = pc64 (if i + 1 < nW then 0x60013e3e#32 else 0x60013e46#32) := by
      rw [hP2, hUlt]; by_cases hlt : i + 1 < nW <;> simp [hlt] <;> rfl
    have hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.word base nW (curW (i + 1))).asSep ⋆ fr := by
      rw [hD2, hD1]; have hU := (cryptoMemV2_mk1_unmatch hMa).2
      rw [wordRegionV2_congr base nW (fun j => if j == i then 0#32 else curW i j) (curW (i + 1))
        (fun j _ => by
          dsimp only [curW]; by_cases hj : j = i <;> simp [hj] <;>
            (by_cases hlt : j < i <;> simp [hlt, show j < i + 1 ↔ j < i by omega]))] at hU
      exact hU
    refine ⟨_, s2, (hBa.trans hB1).trans (boot0Steps_one hS2), by omega,
      hL2.trans (hL1.trans (hLa.trans hL)), hP2',
      by rw [hR2]; exact h1_1.trans ((hRa' .a1).1.trans h1),
      by rw [hR2]; exact h2_1.trans ((hRa' .a2).1.trans h2),
      by rw [hR2]; exact hA3_1, by rw [hR2]; exact hA4_1,
      by rw [hR2]; exact h5_1.trans (hRa' .a5).1,
      by rw [hR2]; exact hR_1.trans ((hRa' .ra).1.trans hR),
      by rw [hR2]; exact hSp_1.trans ((hRa' .sp).1.trans hSpI),
      by rw [hR2]; exact hC_1.trans ((calleeRegs_rf_eq hRa' rfl).trans hC),
      hD2 ▸ hLy1, hM2⟩
  obtain ⟨k, sEnd, hB, _, hL, hP, h1, h2, h3, _, _, hR, hSpE, hC, hLyE, hME⟩ :=
    boot0Loop_iter_vr hStep nW 0 st (by omega)
      ⟨by omega, rfl, by simp [hPos, hPc], hA1, hA2, hA3,
       by rw [hA4]; exact (BitVec.add_zero _).symm, hA5, hRa, rfl, hCal, hLay, by
         rw [wordRegionV2_congr base nW (curW 0) w0 (fun j _ => by dsimp only [curW]; simp)]
         exact hMem⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [wordRegionV2_congr base nW (curW nW) (fun _ => 0#32)
    (fun j hj => by dsimp only [curW]; simp [hj])] at hME
  exact ⟨k, sEnd, hB, hL, hP, h1, h2, h3, hR, hSpE, hC, hLyE, hME⟩

/-- `BitVec.ofNat 32 x &&& (-4) = BitVec.ofNat 32 (4 * (x / 4))` for `x < 2 ^ 32`. -/
theorem bv32_and_neg4_eq {x : Nat} (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x &&& (-4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : 4 * (x / 4) < 2 ^ 32)]
  have hM : ((-4 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 4 := by decide
  rw [hM]; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  by_cases hk2 : k < 2
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  · by_cases hk32 : k < 32
    · have hbit : (2 ^ 32 - 4).testBit k = true := by
        rw [show (2 ^ 32 - 4 : Nat) = 4 * (2 ^ 30 - 1) by decide,
            Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hk' : k = 2 + (k - 2) := by omega
        rw [hk', Nat.pow_add, ← Nat.div_div_eq_div_mul, show 2 ^ 2 = 4 from rfl,
            Nat.mul_div_cancel_left _ (by decide)]
        have h1 := Nat.testBit_two_pow_sub_one (n := 30) (i := k - 2)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h1
        rw [h1]; exact decide_eq_true (by omega)
      rw [hbit, Bool.and_true, Nat.testBit, Nat.testBit,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hk' : k = 2 + (k - 2) := by omega
      rw [hk', Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          show 2 ^ 2 = 4 from rfl, Nat.mul_div_cancel_left _ (by decide)]
    · have hPow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hPow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 4 * (x / 4) < 2 ^ 32) hPow)]
      simp

/-- `(0#32 - dst) &&& 3#32 = BitVec.ofNat 32 ((4 - dst.toNat % 4) % 4)`. -/
theorem bv32_neg_and3_eq (dst : BitVec 32) :
    (0#32 - dst) &&& 3#32 = BitVec.ofNat 32 ((4 - dst.toNat % 4) % 4) := by
  have hModLt : (4 - dst.toNat % 4) % 4 < 4 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (3#32 : BitVec 32).toNat = 3 from rfl, BitVec.toNat_ofNat,
      show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : (4 - dst.toNat % 4) % 4 < 2 ^ 32)]
  have := dst.isLt; omega

/-- `wordBytes (fun _ => 0#32) i = 0`. -/
theorem wordBytes_zero_eq (i : Nat) : wordBytes (fun _ => 0#32) i = 0 := by
  unfold wordBytes; simp only [BitVec.toInt_zero]
  change ([0, 0, 0, 0] : List UInt8).getD (i % 4) 0 = 0
  have hm : i % 4 < 4 := Nat.mod_lt _ (by decide)
  match h : i % 4 with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => omega

/-- **Zero-Assumption General `memset(dst, 0, n)` (`0x6001_3dfc`, all 35 insns, `<= std3`):**
Works for **ANY** `dst` alignment and **ANY** `n < 2 ^ 32` in SRAM, preserving `mmioLog`,
`rvCalleeSaved`, `sp`, and `Bao1xMmioMemLayout`. -/
theorem bao1xBoot0_memset_zero_any (env : MmioEnv 32) (st : MmioState 32) (frame : Mem 32 → Prop)
    (dst ra : BitVec 32) (n : Nat) (dstInit : Nat → UInt8)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_MEMSET)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSr : InSramSpan dst n)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n dstInit).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) := by
  have hT1 := chk_ms_tr1; have hT2 := chk_ms_tr2; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr
  let rf0 := st.mach.data.regs; let cal0 := rfCalleeRegs rf0; let sp0 := rf0.get .sp
  have hRet : ∀ (s : MmioState 32), s.mach.pc = pc64 0x60013e5a#32 →
      s.mmioLog = st.mmioLog → s.mach.data.regs.get .ra = ra →
      s.mach.data.regs.get .sp = sp0 → rfCalleeRegs s.mach.data.regs = cal0 →
      Bao1xMmioMemLayout s.mach.data.dmem →
      (s.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) →
      ∃ k st', Boot0Steps env k s st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = sp0 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rf0.get r) ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) := by
    intro s hP hL hR hSp hC hLy hM
    obtain ⟨s', hS, hL', hP', hR', hD'⟩ :=
      boot0Step_ret env hP hR hRaAl hBr.2.2.2.2.2.2.2.1
    exact ⟨1, s', boot0Steps_one hS, hL'.trans hL, hP', by rw [hR']; exact hSp,
      calleeRegs_to_forall (by rw [hR']; exact hC), hD' ▸ hLy, hD' ▸ hM⟩
  -- Step 1: `a3 := 16`, `BLTU a2, a3, 94`
  obtain ⟨s1, hB1, hL1, hP1, hD1, hLy1, h0_1, h1_1, h2_1, h3_1, _, _, _, _, _, hR_1,
    hSp_1, hC_1⟩ :=
    symV2W_alu_snap env tr_ms_p1 hT1.1 rfl 0x60013dfe#32
      { rfAluSnap rf0 with a3 := 16#32 } hPc hLay rfl
  obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bltu env hP1 hBr.1 (by decide)
  have hUlt16 : (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = decide (n < 16) := by
    rw [h2_1.trans hA2, h3_1, BitVec.ult_eq_decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
    rfl
  have hB12 : Boot0Steps env (tr_ms_p1.length + 1) st s2 := hB1.trans (boot0Steps_one hS2)
  have hL12 : s2.mmioLog = st.mmioLog := hL2.trans hL1
  have hD12 : s2.mach.data.dmem = st.mach.data.dmem := hD2.trans hD1
  have hCal2 : rfCalleeRegs s2.mach.data.regs = cal0 := by rw [hR2]; exact hC_1
  have hRa2 : s2.mach.data.regs.get .ra = ra := by rw [hR2]; exact hR_1.trans hRa
  have hSp2 : s2.mach.data.regs.get .sp = sp0 := by rw [hR2]; exact hSp_1
  have hA0_2 : s2.mach.data.regs.get .a0 = dst := by rw [hR2]; exact h0_1.trans hA0
  have hA1_2 : s2.mach.data.regs.get .a1 = 0#32 := by rw [hR2]; exact h1_1.trans hA1
  have hA2_2 : s2.mach.data.regs.get .a2 = BitVec.ofNat 32 n := by rw [hR2]; exact h2_1.trans hA2
  by_cases hLt16 : n < 16
  · -- Branch 1: `n < 16` (`0x60013e5c`)
    simp only [hUlt16, decide_eq_true hLt16, ↓reduceIte] at hP2
    let rf2 := s2.mach.data.regs
    obtain ⟨s3, hB3, hL3, hP3, hD3, hLy3, h0_3, h1_3, h2_3, h3_3, h4_3, _, _, _, _, hR_3,
      hSp_3, hC_3⟩ :=
      symV2W_alu_snap env tr_ms_lt16 hT2.2.2.2.2.2.1 rfl 0x60013e62#32
        { rfAluSnap rf2 with a3 := 0#32 + rf2.X10, a4 := rf2.X10 + rf2.X12 }
        hP2 (hD12 ▸ hLay) rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ :=
      boot0Step_bltu env hP3 hBr.2.2.2.2.2.2.2.2 (by decide)
    have hA0_3 : s3.mach.data.regs.get .a0 = dst := h0_3.trans hA0_2
    have hA4_3 : s3.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 n := by
      rw [h4_3]; change rf2.get .a0 + rf2.get .a2 = _; rw [hA0_2, hA2_2]
    have hUltN : (s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .a4) = decide (0 < n) := by
      rw [hA0_3, hA4_3, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr hNW]
      by_cases h0 : 0 < n
      · simp [h0]
      · simp [show n = 0 by omega]
    have hD34 : s4.mach.data.dmem = st.mach.data.dmem := hD4.trans (hD3.trans hD12)
    have hCal4 : rfCalleeRegs s4.mach.data.regs = cal0 := by rw [hR4]; exact hC_3.trans hCal2
    have hRa4 : s4.mach.data.regs.get .ra = ra := by rw [hR4]; exact hR_3.trans hRa2
    have hSp4 : s4.mach.data.regs.get .sp = sp0 := by rw [hR4]; exact hSp_3.trans hSp2
    by_cases hPos : 0 < n
    · simp only [hUltN, decide_eq_true hPos, ↓reduceIte] at hP4
      obtain ⟨k5, s5, hB5, hL5, hP5, hR5, hSp5, hC5, hLy5, hM5⟩ :=
        ms_tail_loop env hPos hSr (hD34 ▸ hLay) hP4
          (by rw [hR4]; exact h1_3.trans hA1_2) (by rw [hR4]; exact h2_3.trans hA2_2)
          (by rw [hR4, h3_3]; change 0#32 + rf2.get .a0 = dst; rw [hA0_2, BitVec.zero_add])
          hRa4 hCal4 (hD34 ▸ hMem)
      obtain ⟨k6, s6, hB6, hL6, hP6, hSp6, hC6, hLy6, hM6⟩ :=
        hRet s5 hP5 (hL5.trans (hL4.trans (hL3.trans hL12))) hR5 (hSp5.trans hSp4) hC5 hLy5 hM5
      exact ⟨_, s6, ((hB12.trans hB3).trans (boot0Steps_one hS4)).trans (hB5.trans hB6),
        hL6, hP6, hSp6, hC6, hLy6, hM6⟩
    · have hn0 : n = 0 := by omega
      subst hn0; simp only [hUltN, decide_eq_false hPos, Bool.false_eq_true, ↓reduceIte] at hP4
      obtain ⟨s5, hB5, hL5, hP5, hD5, hLy5, _, _, _, _, _, _, _, _, _, hR_5, hSp_5, hC_5⟩ :=
        symV2W_alu_snap env tr_ms_jmp hT2.2.2.2.2.2.2 rfl 0x60013e5a#32
          (rfAluSnap s4.mach.data.regs) hP4 (hD34 ▸ hLay) rfl
      have hM5 : s5.mach.data.dmem =⋆ (CryptoRegionV2.byte dst 0 (fun _ => 0)).asSep ⋆ frame := by
        rw [hD5, hD34]
        rw [byteRegionV2_congr dst 0 dstInit (fun _ => 0) (fun _ h => by omega)] at hMem
        exact hMem
      obtain ⟨k6, s6, hB6, hL6, hP6, hSp6, hC6, hLy6, hM6⟩ :=
        hRet s5 hP5 (hL5.trans (hL4.trans (hL3.trans hL12)))
          (hR_5.trans hRa4) (hSp_5.trans hSp4) (hC_5.trans hCal4) hLy5 hM5
      exact ⟨_, s6, (((hB12.trans hB3).trans (boot0Steps_one hS4)).trans hB5).trans hB6,
        hL6, hP6, hSp6, hC6, hLy6, hM6⟩
  · -- Branch 2: `16 ≤ n` (`0x60013e02`): head (0..3 B) + words (`nW ≥ 3`) + tail (0..3 B)
    simp only [hUlt16, decide_eq_false hLt16, Bool.false_eq_true, ↓reduceIte] at hP2
    let head : Nat := (4 - dst.toNat % 4) % 4
    have hHeadLt : head < 4 := Nat.mod_lt _ (by decide)
    have hRemGe : 13 ≤ n - head := by omega
    let nW : Nat := (n - head) / 4
    let tail : Nat := (n - head) % 4
    have hNWPos : 0 < nW := by omega
    have hPart : head + (4 * nW + tail) = n := by omega
    let baseAl : BitVec 32 := dst + BitVec.ofNat 32 head
    have hHeadBV : (0#32 - dst) &&& 3#32 = BitVec.ofNat 32 head := bv32_neg_and3_eq dst
    have hBaseAlMod : baseAl.toNat % 4 = 0 := by
      dsimp only [baseAl]; rw [bv32_add_ofNat_toNat_vr (by omega)]; dsimp only [head]; omega
    let bRem : Nat → UInt8 := fun i => dstInit (head + i)
    let bTail0 : Nat → UInt8 := fun i => dstInit (head + 4 * nW + i)
    let pTailAddr : BitVec 32 := baseAl + BitVec.ofNat 32 (4 * nW)
    have hSpMem : (CryptoRegionV2.byte dst n dstInit).asSep =
        (CryptoRegionV2.byte dst head dstInit).asSep ⋆
        (CryptoRegionV2.word baseAl nW (leBytesToWord bRem)).asSep ⋆
        (CryptoRegionV2.byte pTailAddr tail bTail0).asSep := by
      have h1 := byteRegionV2_split_at dst head (4 * nW + tail) dstInit (by omega)
      rw [hPart] at h1
      have h2 := byteRegionV2_split_at baseAl (4 * nW) tail bRem (by omega)
      rw [h1, show dst + BitVec.ofNat 32 head = baseAl from rfl, h2,
          wordRegionV2_leBytesToWord_eq_byte baseAl nW bRem,
          byteRegionV2_congr pTailAddr tail (fun i => bRem (4 * nW + i)) bTail0
            (fun i _ => by dsimp only [bRem, bTail0]; congr 1; omega)]
      ac_rfl
    have hGlueMem : (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.word baseAl nW (fun _ => 0#32)).asSep ⋆
        (CryptoRegionV2.byte pTailAddr tail (fun _ => 0)).asSep =
        (CryptoRegionV2.byte dst n (fun _ => 0)).asSep := by
      have h1 := byteRegionV2_split_at dst head (4 * nW + tail) (fun _ => 0) (by omega)
      rw [hPart] at h1
      have h2 := byteRegionV2_split_at baseAl (4 * nW) tail (fun _ => 0) (by omega)
      rw [h1, show dst + BitVec.ofNat 32 head = baseAl from rfl, h2,
          wordRegionV2_eq_byteRegionV2 baseAl nW (fun _ => 0#32),
          byteRegionV2_congr baseAl (4 * nW) (wordBytes (fun _ => 0#32)) (fun _ => 0)
            (fun i _ => wordBytes_zero_eq i)]
      dsimp only [pTailAddr]; ac_rfl
    let rf2 := s2.mach.data.regs
    obtain ⟨s3, hB3, hL3, hP3, hD3, hLy3, h0_3, h1_3, h2_3, _, h4_3, _, h6_3, _, _, hR_3,
      hSp_3, hC_3⟩ :=
      symV2W_alu_snap env tr_ms_p2 hT1.2.1 rfl 0x60013e0e#32
        { rfAluSnap rf2 with
          a3 := 0#32 - rf2.X10, a6 := (0#32 - rf2.X10) &&& 3#32,
          a4 := rf2.X10 + ((0#32 - rf2.X10) &&& 3#32) } hP2 (hD12 ▸ hLay) rfl
    obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bgeu env hP3 hBr.2.1 (by decide)
    have hA0_3 : s3.mach.data.regs.get .a0 = dst := h0_3.trans hA0_2
    have hA1_3 : s3.mach.data.regs.get .a1 = 0#32 := h1_3.trans hA1_2
    have hA2_3 : s3.mach.data.regs.get .a2 = BitVec.ofNat 32 n := h2_3.trans hA2_2
    have hA6_3 : s3.mach.data.regs.get .a6 = BitVec.ofNat 32 head := by
      rw [h6_3]; change (0#32 - rf2.get .a0) &&& 3#32 = _; rw [hA0_2]; exact hHeadBV
    have hA4_3 : s3.mach.data.regs.get .a4 = baseAl := by
      rw [h4_3]; change rf2.get .a0 + ((0#32 - rf2.get .a0) &&& 3#32) = _
      rw [hA0_2, hHeadBV]
    have hGeHead : (!(s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .a4)) =
        decide (head = 0) := by
      rw [hA0_3, hA4_3, BitVec.ult_eq_decide]
      dsimp only [baseAl]; rw [bv32_add_ofNat_toNat_vr (by omega)]
      by_cases hh : head = 0
      · simp [hh]
      · simp [hh, show dst.toNat < dst.toNat + head by omega]
    have hD34 : s4.mach.data.dmem = st.mach.data.dmem := hD4.trans (hD3.trans hD12)
    have hCal4 : rfCalleeRegs s4.mach.data.regs = cal0 := by rw [hR4]; exact hC_3.trans hCal2
    have hRa4 : s4.mach.data.regs.get .ra = ra := by rw [hR4]; exact hR_3.trans hRa2
    have hSp4 : s4.mach.data.regs.get .sp = sp0 := by rw [hR4]; exact hSp_3.trans hSp2
    -- Head bytes (`head = 0` skip vs `head > 0` `ms_head_loop`) → converge at `0x60013e20`
    let frH := (CryptoRegionV2.word baseAl nW (leBytesToWord bRem)).asSep ⋆
      (CryptoRegionV2.byte pTailAddr tail bTail0).asSep ⋆ frame
    have hAfterHead : ∃ kH sH, Boot0Steps env kH s4 sH ∧ sH.mmioLog = st.mmioLog ∧
        sH.mach.pc = pc64 0x60013e20#32 ∧ sH.mach.data.regs.get .a1 = 0#32 ∧
        sH.mach.data.regs.get .a2 = BitVec.ofNat 32 n ∧ sH.mach.data.regs.get .a4 = baseAl ∧
        sH.mach.data.regs.get .a6 = BitVec.ofNat 32 head ∧ sH.mach.data.regs.get .ra = ra ∧
        sH.mach.data.regs.get .sp = sp0 ∧ rfCalleeRegs sH.mach.data.regs = cal0 ∧
        Bao1xMmioMemLayout sH.mach.data.dmem ∧
        (sH.mach.data.dmem =⋆ (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆ frH) := by
      by_cases hh : head = 0
      · simp only [hGeHead, decide_eq_true hh, ↓reduceIte] at hP4
        refine ⟨0, s4, .refl _, hL4.trans (hL3.trans hL12), hP4,
          by rw [hR4]; exact hA1_3, by rw [hR4]; exact hA2_3,
          by rw [hR4]; exact hA4_3, by rw [hR4]; exact hA6_3, hRa4, hSp4, hCal4, hD34 ▸ hLay, ?_⟩
        rw [hD34]; rw [hSpMem] at hMem
        have hZ0 : (CryptoRegionV2.byte dst head dstInit).asSep =
            (CryptoRegionV2.byte dst head (fun _ => 0)).asSep :=
          byteRegionV2_congr dst head dstInit (fun _ => 0) (fun j hj => by omega)
        rw [hZ0] at hMem; dsimp only [frH]; exact sep_rw (by ac_rfl) hMem
      · simp only [hGeHead, decide_eq_false hh, Bool.false_eq_true, ↓reduceIte] at hP4
        let rf4 := s4.mach.data.regs
        obtain ⟨s5, hB5, hL5, hP5, hD5, hLy5, _, h1_5, h2_5, h3_5, h4_5, h5_5, h6_5, _, _,
          hR_5, hSp_5, hC_5⟩ :=
          symV2W_alu_snap env tr_ms_hpre hT1.2.2.1 rfl 0x60013e16#32
            { rfAluSnap rf4 with a5 := 0#32 + rf4.X16, a3 := 0#32 + rf4.X10 }
            hP4 (hD34 ▸ hLay) rfl
        obtain ⟨k6, s6, hB6, hL6, hP6, h1_6, h2_6, h4_6, h6_6, hR6, hSp6, hC6, hLy6, hM6⟩ :=
          ms_head_loop env (b0 := dstInit) (fr := frH) (by omega : 0 < head)
            ⟨hSr.1, by have := hSr.2; omega⟩ hLy5 hP5
            (h1_5.trans (get_eq_of_rf hR4 hA1_3)) (h2_5.trans (get_eq_of_rf hR4 hA2_3))
            (by rw [h3_5]; change 0#32 + s4.mach.data.regs.get .a0 = dst
                rw [hR4, hA0_3, BitVec.zero_add])
            (h4_5.trans (get_eq_of_rf hR4 hA4_3))
            (by rw [h5_5]; change 0#32 + s4.mach.data.regs.get .a6 = _
                rw [hR4, hA6_3, BitVec.zero_add])
            (h6_5.trans (get_eq_of_rf hR4 hA6_3))
            (hR_5.trans hRa4) (hC_5.trans hCal4)
            (by rw [hD5, hD34]; rw [hSpMem] at hMem
                exact sep_rw (by dsimp only [frH]; ac_rfl) hMem)
        exact ⟨_, s6, hB5.trans hB6, hL6.trans (hL5.trans (hL4.trans (hL3.trans hL12))),
          hP6, h1_6, h2_6, h4_6, h6_6, hR6, hSp6.trans (hSp_5.trans hSp4), hC6, hLy6, hM6⟩
    obtain ⟨kH, sH, hBH, hLH, hPH, h1H, h2H, h4H, h6H, hRH, hSpH, hCH, hLyH, hMH⟩ := hAfterHead
    -- `p3` + `BGEU a4, a3` (not taken since `nW ≥ 3`) + `p4` (`a5 := 0`)
    have hSubN : BitVec.ofNat 32 n - BitVec.ofNat 32 head = BitVec.ofNat 32 (n - head) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : head < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : n - head < 2 ^ 32)]
      omega
    have hAndM4 : BitVec.ofNat 32 (n - head) &&& (-4 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (4 * nW) := bv32_and_neg4_eq (by omega)
    let m4bv := (-4 : Int64).toBitVec.setWidth 32
    let rfH := sH.mach.data.regs
    obtain ⟨s7, hB7, hL7, hP7, hD7, hLy7, _, h1_7, h2_7, h3_7, h4_7, _, _, _, _,
      hR_7, hSp_7, hC_7⟩ :=
      symV2W_alu_snap env tr_ms_p3 hT1.2.2.2.2.2.1 rfl 0x60013e2a#32
        { rfAluSnap rfH with
          a2 := rfH.X12 - rfH.X16, a3 := ((rfH.X12 - rfH.X16) &&& m4bv) + rfH.X14 }
        hPH hLyH rfl
    have hA2_7 : s7.mach.data.regs.get .a2 = BitVec.ofNat 32 (n - head) := by
      rw [h2_7]; change rfH.get .a2 - rfH.get .a6 = _; rw [h2H, h6H]; exact hSubN
    have hA3_7 : s7.mach.data.regs.get .a3 = pTailAddr := by
      rw [h3_7]; change ((rfH.get .a2 - rfH.get .a6) &&& m4bv) + rfH.get .a4 = _
      rw [h2H, h6H, h4H, hSubN]; dsimp only [m4bv]; rw [hAndM4, BitVec.add_comm]
    have hA4_7 : s7.mach.data.regs.get .a4 = baseAl := h4_7.trans h4H
    obtain ⟨s8, hS8, hL8, hP8, hR8, hD8⟩ := boot0Step_bgeu env hP7 hBr.2.2.2.1 (by decide)
    have hBaseNW : baseAl.toNat + 4 * nW < 2 ^ 32 := by
      have := bv32_add_ofNat_toNat_vr (p := dst) (k := head) (by omega)
      dsimp only [baseAl]; omega
    have hGeW : (!(s7.mach.data.regs.get .a4).ult (s7.mach.data.regs.get .a3)) = false := by
      rw [hA4_7, hA3_7, BitVec.ult_eq_decide]
      dsimp only [pTailAddr]; rw [bv32_add_ofNat_toNat_vr hBaseNW]
      simp [show baseAl.toNat < baseAl.toNat + 4 * nW by omega]
    simp only [hGeW, Bool.false_eq_true, ↓reduceIte] at hP8
    let rf8 := s8.mach.data.regs
    obtain ⟨s9, hB9, hL9, hP9, hD9, hLy9, _, h1_9, h2_9, h3_9, h4_9, h5_9, _, _, _,
      hR_9, hSp_9, hC_9⟩ :=
      symV2W_alu_snap env tr_ms_p4 hT1.2.2.2.2.2.2 rfl 0x60013e3e#32
        { rfAluSnap rf8 with
          a6 := rf8.X11 &&& 255#32, a5 := (rf8.X11 &&& 255#32) * 0x01010101#32 }
        hP8 (hD8 ▸ hLy7) rfl
    have hA1_8 : s8.mach.data.regs.get .a1 = 0#32 := get_eq_of_rf hR8 (h1_7.trans h1H)
    have hA5_9 : s9.mach.data.regs.get .a5 = 0#32 := by
      rw [h5_9]; change (s8.mach.data.regs.get .a1 &&& 255#32) * 0x01010101#32 = 0#32
      rw [hA1_8]; rfl
    have hCal9 : rfCalleeRegs s9.mach.data.regs = cal0 :=
      hC_9.trans (cal_eq_of_rf hR8 (hC_7.trans hCH))
    have hRa9 : s9.mach.data.regs.get .ra = ra := hR_9.trans (get_eq_of_rf hR8 (hR_7.trans hRH))
    have hSp9 : s9.mach.data.regs.get .sp = sp0 := hSp_9.trans (get_eq_of_rf hR8 (hSp_7.trans hSpH))
    have hD79 : s9.mach.data.dmem = sH.mach.data.dmem := hD9.trans (hD8.trans hD7)
    -- Word loop (`ms_word_loop`)
    let frW := (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte pTailAddr tail bTail0).asSep ⋆ frame
    obtain ⟨k10, s10, hB10, hL10, hP10, h1_10, h2_10, h3_10, hR10, hSp10, hC10, hLy10, hM10⟩ :=
      ms_word_loop env (w0 := leBytesToWord bRem) (fr := frW) hNWPos hBaseAlMod
        (inSramSpan_sub_vr hSr (by omega)) hLy9 hP9
        (h1_9.trans hA1_8) (h2_9.trans (get_eq_of_rf hR8 hA2_7))
        (h3_9.trans (get_eq_of_rf hR8 hA3_7)) (h4_9.trans (get_eq_of_rf hR8 hA4_7))
        hA5_9 hRa9 hCal9
        (by rw [hD79]; exact sep_rw (by dsimp only [frH, frW]; ac_rfl) hMH)
    -- Epilogue (`tr_ms_ep` + `BGEU a3, a4` + optional `ms_tail_loop`)
    have hAnd3 : BitVec.ofNat 32 (n - head) &&& 3#32 = BitVec.ofNat 32 tail := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 3 from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (by omega : n - head < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : tail < 2 ^ 32)]
    let rf10 := s10.mach.data.regs
    obtain ⟨s11, hB11, hL11, hP11, hD11, hLy11, _, h1_11, h2_11, h3_11, h4_11, _, _, _, _,
      hR_11, hSp_11, hC_11⟩ :=
      symV2W_alu_snap env tr_ms_ep hT2.2.2.1 rfl 0x60013e4c#32
        { rfAluSnap rf10 with
          a2 := rf10.X12 &&& 3#32, a4 := rf10.X13 + (rf10.X12 &&& 3#32) } hP10 hLy10 rfl
    obtain ⟨s12, hS12, hL12, hP12, hR12, hD12'⟩ :=
      boot0Step_bgeu env hP11 hBr.2.2.2.2.2.1 (by decide)
    have hA2_11 : s11.mach.data.regs.get .a2 = BitVec.ofNat 32 tail := by
      rw [h2_11]; change rf10.get .a2 &&& 3#32 = _; rw [h2_10]; exact hAnd3
    have hA3_11 : s11.mach.data.regs.get .a3 = pTailAddr := h3_11.trans h3_10
    have hA4_11 : s11.mach.data.regs.get .a4 = pTailAddr + BitVec.ofNat 32 tail := by
      rw [h4_11]; change rf10.get .a3 + (rf10.get .a2 &&& 3#32) = _
      rw [h3_10, h2_10, hAnd3]
    have hSrTail : InSramSpan pTailAddr tail := by
      have hSrRem := inSramSpan_sub_vr hSr (off := head) (len := 4 * nW + tail) (by omega)
      exact inSramSpan_sub_vr hSrRem (off := 4 * nW) (len := tail) (by omega)
    have hTailNW : pTailAddr.toNat + tail < 2 ^ 32 := inSramSpan_noWrap hSrTail
    have hGeT : (!(s11.mach.data.regs.get .a3).ult (s11.mach.data.regs.get .a4)) =
        decide (tail = 0) := by
      rw [hA3_11, hA4_11, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr hTailNW]
      by_cases ht : tail = 0
      · simp [ht]
      · simp [ht, show pTailAddr.toNat < pTailAddr.toNat + tail by omega]
    have hPref := ((((((hB12.trans hB3).trans (boot0Steps_one hS4)).trans hBH).trans
      hB7).trans (boot0Steps_one hS8)).trans hB9).trans
      ((hB10.trans hB11).trans (boot0Steps_one hS12))
    have hLog12 : s12.mmioLog = st.mmioLog :=
      hL12.trans (hL11.trans (hL10.trans (hL9.trans (hL8.trans (hL7.trans hLH)))))
    have hCal12 : rfCalleeRegs s12.mach.data.regs = cal0 := by rw [hR12]; exact hC_11.trans hC10
    have hRa12 : s12.mach.data.regs.get .ra = ra := by rw [hR12]; exact hR_11.trans hR10
    have hSp12 : s12.mach.data.regs.get .sp = sp0 := by
      rw [hR12]; exact hSp_11.trans (hSp10.trans hSp9)
    have hD1012 : s12.mach.data.dmem = s10.mach.data.dmem := hD12'.trans hD11
    by_cases ht : tail = 0
    · simp only [hGeT, decide_eq_true ht, ↓reduceIte] at hP12
      have hM12 : s12.mach.data.dmem =⋆
          (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame := by
        rw [hD1012, ← hGlueMem]
        have hZT : (CryptoRegionV2.byte pTailAddr tail bTail0).asSep =
            (CryptoRegionV2.byte pTailAddr tail (fun _ => 0)).asSep :=
          byteRegionV2_congr pTailAddr tail bTail0 (fun _ => 0) (fun j hj => by omega)
        exact sep_rw (by dsimp only [frW]; rw [hZT]; ac_rfl) hM10
      obtain ⟨kF, sF, hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩ :=
        hRet s12 hP12 hLog12 hRa12 hSp12 hCal12 (hD1012 ▸ hLy10) hM12
      exact ⟨_, sF, hPref.trans hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩
    · simp only [hGeT, decide_eq_false ht, Bool.false_eq_true, ↓reduceIte] at hP12
      let frT := (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.word baseAl nW (fun _ => 0#32)).asSep ⋆ frame
      obtain ⟨k13, s13, hB13, hL13, hP13, hR13, hSp13, hC13, hLy13, hM13⟩ :=
        ms_tail_loop env (b0 := bTail0) (fr := frT) (by omega : 0 < tail) hSrTail
          (hD1012 ▸ hLy10) hP12
          (by rw [hR12]; exact h1_11.trans h1_10) (by rw [hR12]; exact hA2_11)
          (by rw [hR12]; exact hA3_11) hRa12 hCal12
          (by rw [hD1012]; exact sep_rw (by dsimp only [frW, frT]; ac_rfl) hM10)
      have hM13' : s13.mach.data.dmem =⋆
          (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame := by
        rw [← hGlueMem]; exact sep_rw (by dsimp only [frT]; ac_rfl) hM13
      obtain ⟨kF, sF, hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩ :=
        hRet s13 hP13 (hL13.trans hLog12) hR13 (hSp13.trans hSp12) hC13 hLy13 hM13'
      exact ⟨_, sF, (hPref.trans hB13).trans hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩

/-- Word-region specialization of `bao1xBoot0_memset_zero_any`. -/
theorem bao1xBoot0_memset_zero_word (env : MmioEnv 32) (st : MmioState 32) (frame : Mem 32 → Prop)
    (dst ra : BitVec 32) (nW : Nat) (dstInit : Nat → BitVec 32)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_MEMSET)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nW))
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSr : InSramSpan dst (4 * nW))
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word dst nW dstInit).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word dst nW (fun _ => 0#32)).asSep ⋆ frame) := by
  rw [wordRegionV2_eq_byteRegionV2 dst nW dstInit] at hMem
  obtain ⟨k, st', hB, hL, hP, hSp, hC, hLy, hM⟩ :=
    bao1xBoot0_memset_zero_any env st frame dst ra (4 * nW) (wordBytes dstInit)
      hLay hPc hA0 hA1 hA2 hRa hRaAl hSr hMem
  refine ⟨k, st', hB, hL, hP, hSp, hC, hLy, ?_⟩
  rw [wordRegionV2_eq_byteRegionV2 dst nW (fun _ => 0#32),
      byteRegionV2_congr dst (4 * nW) (wordBytes (fun _ => 0#32)) (fun _ => 0)
        (fun i _ => wordBytes_zero_eq i)]
  exact hM

/-! ## 5. Zero-Assumption M0-MMIO-to-SRAM 64-Byte `memcpy` (`0x6001_3df4`) -/

private noncomputable def tr_m0_pre : MbTrace := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116)),
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, .int64 12⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_m0_al : MbTrace := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_m0_mid : MbTrace := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_m0_lp0 : MbTrace := [(0x60013eb2#32, 2, .ADD .a2 .x0 .s0)]
private noncomputable def tr_m0_sw1 : MbTrace := [(0x60013eb6#32, 4, .SW .a5 ⟨.t6, .int64 0⟩)]
private noncomputable def tr_m0_inc : MbTrace := [
  (0x60013eba#32, 2, .ADDI .t6 .t6 (.int64 4)), (0x60013ebc#32, 2, .ADDI .a2 .a2 (.int64 4))]
private noncomputable def tr_m0_ep1 : MbTrace := [
  (0x60013ec2#32, 4, .ADD .a1 .s0 .a4), (0x60013ec6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013eca#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_m0_ep2 : MbTrace := [
  (0x60013ed2#32, 2, .JAL .x0 (.int64 28)), (0x60013eee#32, 2, .LW .s0 ⟨.sp, .int64 12⟩),
  (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_m0_tr :
    boot0CheckTrace tr_m0_pre ∧ boot0CheckTrace tr_m0_al ∧ boot0CheckTrace tr_m0_mid ∧
    boot0CheckTrace tr_m0_lp0 ∧ boot0CheckTrace tr_m0_sw1 ∧ boot0CheckTrace tr_m0_inc ∧
    boot0CheckTrace tr_m0_ep1 ∧ boot0CheckTrace tr_m0_ep2 := by decide

private theorem chk_m0_br :
    boot0FetchDecode 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) ∧
    boot0FetchDecode 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) ∧
    boot0FetchDecode 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) ∧
    boot0FetchDecode 0x60013eae#32 = some (4, ⟨.BGEU .t6 .a3 (.int64 20)⟩) ∧
    boot0FetchDecode 0x60013eb4#32 = some (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x60013ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) ∧
    boot0FetchDecode 0x60013ece#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 16)⟩) ∧
    boot0FetchDecode 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem lkey600_ap_m0 (j : Nat) (hj : j < 16) :
    boot0Aperture (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) = .m0 := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
  | _ + 16, h => omega

private theorem lkey600_al (j : Nat) (hj : j < 16) :
    isAligned .W32 (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) = true := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
  | _ + 16, h => omega

/-- **Zero-Assumption 64-Byte M0-MMIO-to-SRAM `memcpy(dst, 0x4002_0600, 64)` (`0x6001_3df4`):**
Reads 16 32-bit digest words from `HW_SEG_LKEY_MEM + 0x600#32` (`0x4002_0600..0x4002_0640`),
recording 16 sequential M0 `.read` events in `mmioLog` and writing the exact 64 digest bytes
`wordBytes w` to `dst`, preserving `Bao1xMmioMemLayout` and `rvCalleeSaved`. -/
theorem bao1xBoot0_memcpy_m0_to_sram_64 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase dst ra : BitVec 32)
    (stackW dstInit : Nat → BitVec 32)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst)
    (hA1 : st.mach.data.regs.get .a1 = HW_SEG_LKEY_MEM + 0x600#32)
    (hA2 : st.mach.data.regs.get .a2 = 64#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSr : InSramSpan spBase 16)
    (hDstAl : dst.toNat % 4 = 0) (hDstSr : InSramSpan dst 64)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word dst 16 dstInit).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' w : Nat → BitVec 32) (evs : List (MmioEvent 32)),
      Boot0Steps env k st st' ∧ st'.mmioLog = evs ++ st.mmioLog ∧
      evs = ((List.range 16).map fun j =>
        .read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) (w j) 32).reverse ∧
      HasOrderedMmio evs ((List.range 16).map fun j =>
        .read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) (w j) 32) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word dst 16 w).asSep ⋆ frame) := by
  have hT := chk_m0_tr; have hBr := chk_m0_br
  have hSpNW := inSramSpan_noWrap hSpSr; have hDstNW := inSramSpan_noWrap hDstSr
  let rf0 := st.mach.data.regs; let cal0 := rfCalleeRegs rf0
  let src0 : BitVec 32 := HW_SEG_LKEY_MEM + 0x600#32
  -- Prologue (`tr_m0_pre`)
  let stW1 : Nat → BitVec 32 := fun j => if j == 3 then rf0.get .s0 else stackW j
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 spBase 16#32)]
  have hAg0 : r0.agrees ⟨.word spBase 4 stackW, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp, hSp, rfl⟩
  let frSp := (CryptoRegionV2.word dst 16 dstInit).asSep ⋆ frame
  obtain ⟨s1, hB1, hL1, hP1, hM1s, hLy1, h0_1, h1_1, h2_1, h3_1, _, _, _, _, _, hR_1,
    hSp_1, hC_1⟩ :=
    symV2W_mk1_snap env tr_m0_pre hT.1 (r0 := .word spBase 4 stackW) (r1 := .word spBase 4 stW1)
      (frame := frSp) 0x60013e6e#32
      { rfAluSnap rf0 with a3 := 16#32, sp := spBase + (16#32 + (-16#32)) }
      hPc hAg0 ⟨hSpAl, Nat.le_of_lt hSpNW⟩ (sep_rw (by dsimp only [frSp]; ac_rfl) hMem)
      hSpSr hLay rfl
  obtain ⟨s2, hS2, hL2, hP2, hR2, hD2⟩ := boot0Step_bltu env hP1 hBr.1 (by decide)
  have hBr2 : (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = false := by
    rw [h2_1.trans hA2, h3_1]; rfl
  simp only [hBr2, Bool.false_eq_true, ↓reduceIte] at hP2
  have hSp2 : s2.mach.data.regs.get .sp = spBase := by rw [hR2, hSp_1]; simp
  have hRa2 : s2.mach.data.regs.get .ra = ra := by rw [hR2]; exact hR_1.trans hRa
  have hCal2 : rfCalleeRegs s2.mach.data.regs = cal0 := by rw [hR2]; exact hC_1
  have hA0_2 : s2.mach.data.regs.get .a0 = dst := by rw [hR2]; exact h0_1.trans hA0
  have hA1_2 : s2.mach.data.regs.get .a1 = src0 := by rw [hR2]; exact h1_1.trans hA1
  have hA2_2 : s2.mach.data.regs.get .a2 = 64#32 := by rw [hR2]; exact h2_1.trans hA2
  -- `tr_m0_al` + `BGEU a0, t6` (taken since `dst % 4 = 0`)
  let rf2 := s2.mach.data.regs
  obtain ⟨s3, hB3, hL3, hP3, hD3, hLy3, h0_3, h1_3, h2_3, _, _, _, h6_3, _, ht6_3, hR_3,
    hSp_3, hC_3⟩ :=
    symV2W_alu_snap env tr_m0_al hT.2.1 rfl 0x60013e7e#32
      { rfAluSnap rf2 with
        a3 := 0#32 - rf2.X10, a6 := (0#32 - rf2.X10) &&& 3#32,
        t6 := rf2.X10 + ((0#32 - rf2.X10) &&& 3#32) } hP2 (hD2 ▸ hLy1) rfl
  have hA6Z : (0#32 - dst) &&& 3#32 = 0#32 := aligned4_neg_and3 hDstAl
  have hA6_3 : s3.mach.data.regs.get .a6 = 0#32 := by
    rw [h6_3]; change (0#32 - rf2.get .a0) &&& 3#32 = 0#32; rw [hA0_2]; exact hA6Z
  have hT6_3 : s3.mach.data.regs.get .t6 = dst := by
    rw [ht6_3]; change rf2.get .a0 + ((0#32 - rf2.get .a0) &&& 3#32) = dst
    rw [hA0_2, hA6Z, BitVec.add_zero]
  obtain ⟨s4, hS4, hL4, hP4, hR4, hD4⟩ := boot0Step_bgeu env hP3 hBr.2.1 (by decide)
  have hBr4 : (!(s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .t6)) = true := by
    rw [h0_3.trans hA0_2, hT6_3]; simp [BitVec.ult_eq_decide]
  simp only [hBr4, ↓reduceIte] at hP4
  -- `tr_m0_mid` + `BNE a2, 0` (not taken) + `BGEU t6, a3` (not taken) + `tr_m0_lp0`
  let rf4 := s4.mach.data.regs
  let m4bv := (-4 : Int64).toBitVec.setWidth 32
  obtain ⟨s5, hB5, hL5, hP5, hD5, hLy5, _, _, h2_5, h3_5, h4_5, _, _, h7_5, ht6_5, hR_5,
    hSp_5, hC_5⟩ :=
    symV2W_alu_snap env tr_m0_mid hT.2.2.1 rfl 0x60013eac#32
      { rfAluSnap rf4 with
        a7 := rf4.X12 - rf4.X16, a4 := (rf4.X12 - rf4.X16) &&& m4bv,
        a2 := (rf4.X11 + rf4.X16) &&& 3#32,
        a3 := rf4.X31 + ((rf4.X12 - rf4.X16) &&& m4bv),
        cal := { rfCalleeRegs rf4 with s0 := rf4.X11 + rf4.X16 } } hP4 (hD4 ▸ hLy3) rfl
  have hA1_4 : rf4.get .a1 = src0 := by dsimp only [rf4]; rw [hR4]; exact h1_3.trans hA1_2
  have hA2_4 : rf4.get .a2 = 64#32 := by dsimp only [rf4]; rw [hR4]; exact h2_3.trans hA2_2
  have hA6_4 : rf4.get .a6 = 0#32 := by dsimp only [rf4]; rw [hR4]; exact hA6_3
  have hT6_4 : rf4.get .t6 = dst := by dsimp only [rf4]; rw [hR4]; exact hT6_3
  have hA2_5 : s5.mach.data.regs.get .a2 = 0#32 := by
    rw [h2_5]; change (rf4.get .a1 + rf4.get .a6) &&& 3#32 = 0#32; rw [hA1_4, hA6_4]; decide
  have hA3_5 : s5.mach.data.regs.get .a3 = dst + 64#32 := by
    rw [h3_5]; change rf4.get .t6 + ((rf4.get .a2 - rf4.get .a6) &&& m4bv) = dst + 64#32
    rw [hT6_4, hA2_4, hA6_4, show (64#32 - 0#32) &&& m4bv = 64#32 by dsimp only [m4bv]; decide]
  have hA4_5 : s5.mach.data.regs.get .a4 = 64#32 := by
    rw [h4_5]; change (rf4.get .a2 - rf4.get .a6) &&& m4bv = 64#32
    rw [hA2_4, hA6_4]; dsimp only [m4bv]; decide
  have hA7_5 : s5.mach.data.regs.get .a7 = 64#32 := by
    rw [h7_5]; change rf4.get .a2 - rf4.get .a6 = 64#32; rw [hA2_4, hA6_4]; rfl
  have hT6_5 : s5.mach.data.regs.get .t6 = dst := ht6_5.trans hT6_4
  have hCal4 : rfCalleeRegs rf4 = cal0 := by dsimp only [rf4]; rw [hR4]; exact hC_3.trans hCal2
  have hCal5 : rfCalleeRegs s5.mach.data.regs = { cal0 with s0 := src0 } := by
    rw [hC_5]; have hAdd : rf4.X11 + rf4.X16 = src0 := by
      change rf4.get .a1 + rf4.get .a6 = src0; rw [hA1_4, hA6_4, BitVec.add_zero]
    rw [hAdd, hCal4]
  obtain ⟨s6, hS6, hL6, hP6, hR6, hD6⟩ := boot0Step_bne env hP5 hBr.2.2.1 (by decide)
  have hBr6 : (s5.mach.data.regs.get .a2 != s5.mach.data.regs.get .x0) = false := by rw [hA2_5]; rfl
  simp only [hBr6, Bool.false_eq_true, ↓reduceIte] at hP6
  obtain ⟨s7, hS7, hL7, hP7, hR7, hD7⟩ := boot0Step_bgeu env hP6 hBr.2.2.2.1 (by decide)
  have hBr7 : (!(s6.mach.data.regs.get .t6).ult (s6.mach.data.regs.get .a3)) = false := by
    rw [hR6, hT6_5, hA3_5, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr (k := 64) hDstNW]; simp
  simp only [hBr7, Bool.false_eq_true, ↓reduceIte] at hP7
  let rf7 := s7.mach.data.regs
  obtain ⟨s8, hB8, hL8, hP8, hD8, hLy8, _, _, h2_8, h3_8, h4_8, _, _, h7_8, ht6_8, hR_8,
    hSp_8, hC_8⟩ :=
    symV2W_alu_snap env tr_m0_lp0 hT.2.2.2.1 rfl 0x60013eb4#32
      { rfAluSnap rf7 with a2 := 0#32 + rf7.X8 } hP7 (hD7 ▸ hD6 ▸ hLy5) rfl
  have hCal7 : rfCalleeRegs rf7 = { cal0 with s0 := src0 } := by
    dsimp only [rf7]; rw [hR7, hR6]; exact hCal5
  have hCal8 : rfCalleeRegs s8.mach.data.regs = { cal0 with s0 := src0 } := hC_8.trans hCal7
  have hA2_8 : s8.mach.data.regs.get .a2 = src0 := by
    rw [h2_8]; have hs0 : rf7.X8 = src0 := congrArg CalleeRegs.s0 hCal7
    rw [hs0, BitVec.zero_add]
  have hD18 : s8.mach.data.dmem = s1.mach.data.dmem :=
    hD8.trans (hD7.trans (hD6.trans (hD5.trans (hD4.trans (hD3.trans hD2)))))
  have hL18 : s8.mmioLog = st.mmioLog :=
    hL8.trans (hL7.trans (hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1))))))
  have hSp8 : s8.mach.data.regs.get .sp = spBase :=
    hSp_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 (hSp_5.trans
      (get_eq_of_rf hR4 (hSp_3.trans hSp2)))))
  have hRa8 : s8.mach.data.regs.get .ra = ra :=
    hR_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 (hR_5.trans
      (get_eq_of_rf hR4 (hR_3.trans hRa2)))))
  have hA3_8 : s8.mach.data.regs.get .a3 = dst + 64#32 :=
    h3_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA3_5))
  have hA4_8 : s8.mach.data.regs.get .a4 = 64#32 :=
    h4_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA4_5))
  have hA7_8 : s8.mach.data.regs.get .a7 = 64#32 :=
    h7_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA7_5))
  have hT6_8 : s8.mach.data.regs.get .t6 = dst :=
    ht6_8.trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hT6_5))
  -- 16-iteration M0 MMIO word-read + SRAM word-write loop
  let frDst := (CryptoRegionV2.word spBase 4 stW1).asSep ⋆ frame
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    ∃ (w : Nat → BitVec 32) (evs : List (MmioEvent 32)),
      i ≤ 16 ∧ s.mmioLog = evs ++ st.mmioLog ∧
      evs = ((List.range i).map fun j =>
        .read (src0 + BitVec.ofNat 32 (4 * j)) (w j) 32).reverse ∧
      HasOrderedMmio evs ((List.range i).map fun j =>
        .read (src0 + BitVec.ofNat 32 (4 * j)) (w j) 32) ∧
      s.mach.pc = pc64 (if i < 16 then 0x60013eb4#32 else 0x60013ec2#32) ∧
      s.mach.data.regs.get .a2 = src0 + BitVec.ofNat 32 (4 * i) ∧
      s.mach.data.regs.get .a3 = dst + 64#32 ∧ s.mach.data.regs.get .a4 = 64#32 ∧
      s.mach.data.regs.get .a7 = 64#32 ∧ s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) ∧
      s.mach.data.regs.get .sp = spBase ∧ s.mach.data.regs.get .ra = ra ∧
      rfCalleeRegs s.mach.data.regs = { cal0 with s0 := src0 } ∧
      Bao1xMmioMemLayout s.mach.data.dmem ∧
      (s.mach.data.dmem =⋆
        (CryptoRegionV2.word dst 16 (fun j => if j < i then w j else dstInit j)).asSep ⋆ frDst)
  have hStep : ∀ i s, Inv i s → i < 16 → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨w, evs, _, hL, hEvsEq, hOrd, hP, h2, h3, h4, h7, ht6, hSpI, hRaI, hCI, hLyI, hMI⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let addrI := src0 + BitVec.ofNat 32 (4 * i)
    let wi := env.mmioRead s.tick addrI 32
    have hLw := boot0Step_mmio_lw (env := env) (st := s) (addr := addrI) hLyI hP
      hBr.2.2.2.2.1 (by rw [h2]; exact BitVec.add_zero _)
      (lkey600_al i hi) (Or.inl (lkey600_ap_m0 i hi))
    let sa := mkNextState env s (s.mach.data.regs.set .a5 wi) s.mach.data.dmem 0x60013eb6#32
      (.read addrI wi 32 :: s.mmioLog)
    have hSaNe : ∀ {r : Reg}, r ≠ .a5 → sa.mach.data.regs.get r = s.mach.data.regs.get r :=
      fun hne => by dsimp only [sa, mkNextState]; exact RegFile.get_set_of_ne _ hne.symm _
    have hSaA5 : sa.mach.data.regs.get .a5 = wi := by
      dsimp only [sa, mkNextState]; exact RegFile.get_set_same _ (by decide) _
    let curW : Nat → BitVec 32 := fun j => if j < i then w j else dstInit j
    let ms0 : CryptoMemV2 := ⟨.word dst 16 curW, .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 sa.mach.data.regs
      [(.a5, .val wi), (.t6, .ptr 0 dst (BitVec.ofNat 32 (4 * i)))]
    have hAgA : rs0.agrees ms0 sa.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, hSaA5, trivial⟩
      · exact ⟨by simp, (hSaNe (r := .t6) (by decide)).trans ht6, rfl⟩
    have hOffN : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i := Nat.mod_eq_of_lt (by omega)
    have hSw := symV2_sw0_word_vr 4 .a5 .t6 0x60013eb6#32 dst wi 0 16 curW
      (BitVec.ofNat 32 (4 * i)) rs0 ms0 rfl rfl rfl (by omega) (by omega)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_m0_sw1 ⟨0x60013eb6#32, rs0, ms0⟩ =
        some ⟨0x60013eba#32, rs0,
          ms0.set 0 (.word dst 16 (fun j => if j == i then wi else curW j))⟩ := by
      unfold tr_m0_sw1 cryptoSymTraceV2W
      simp only [beq_self_eq_true, Bool.true_and, opStoreMaskOk, hSw]
      rw [hOffN, show 4 * i / 4 = i by omega]; rfl
    have hM0 : ms0.Matches frDst sa.mach.data.dmem :=
      cryptoMemV2_mk1_matches ⟨hDstAl, Nat.le_of_lt hDstNW⟩ hMI
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hDstSr
    obtain ⟨sa1, hBa1, hLa1, ⟨hPa1, hRa1, hMa1⟩, _, hLya1, _⟩ :=
      cryptoSymTraceV2W_sound env (fun t => t == 0) tr_m0_sw1 (st := sa) hT.2.2.2.2.1
        ⟨rfl, hAgA, hM0⟩ hSr0 hLyI hRun1
    let rfa1 := sa1.mach.data.regs
    obtain ⟨sb, hBb, hLb, hPb, hDb, hLyb, _, _, h2b, h3b, h4b, _, _, h7b, ht6b, hRb,
      hSpb, hCb⟩ :=
      symV2W_alu_snap env tr_m0_inc hT.2.2.2.2.2.1 rfl 0x60013ebe#32
        { rfAluSnap rfa1 with t6 := rfa1.X31 + 4#32, a2 := rfa1.X12 + 4#32 }
        hPa1 hLya1 rfl
    have hSa1T6 : sa1.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) := (hRa1 .t6).1
    have hSa1A2 : sa1.mach.data.regs.get .a2 = sa.mach.data.regs.get .a2 := (hRa1 .a2).1
    have hT6b : sb.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [ht6b]; change sa1.mach.data.regs.get .t6 + 4#32 = _
      rw [hSa1T6, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA2b : sb.mach.data.regs.get .a2 = src0 + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [h2b]; change sa1.mach.data.regs.get .a2 + 4#32 = _
      rw [hSa1A2, hSaNe (by decide), h2, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA3b : sb.mach.data.regs.get .a3 = dst + 64#32 :=
      h3b.trans ((hRa1 .a3).1.trans ((hSaNe (by decide)).trans h3))
    obtain ⟨sc, hSc, hLc, hPc', hRc, hDc⟩ :=
      boot0Step_bltu env hPb hBr.2.2.2.2.2.1 (by decide)
    have hUlt : (sb.mach.data.regs.get .t6).ult (sb.mach.data.regs.get .a3) =
        decide (i + 1 < 16) := by
      rw [hT6b, hA3b, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr (by omega),
          bv32_add_ofNat_toNat_vr (k := 64) hDstNW]
      by_cases hlt : i + 1 < 16
      · simp [hlt, show dst.toNat + 4 * (i + 1) < dst.toNat + 64 by omega]
      · simp [hlt, show ¬(dst.toNat + 4 * (i + 1) < dst.toNat + 64) by omega]
    let w' : Nat → BitVec 32 := fun j => if j = i then wi else w j
    have hEvsEq' : .read addrI wi 32 :: evs =
        ((List.range (i + 1)).map fun j =>
          .read (src0 + BitVec.ofNat 32 (4 * j)) (w' j) 32).reverse := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append, hEvsEq]
      congr 1
      · dsimp only [w', addrI]; simp
      · congr 1; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
        dsimp only [w']; simp [show j ≠ i by omega]
    have hOrd' : HasOrderedMmio (.read addrI wi 32 :: evs)
        ((List.range (i + 1)).map fun j => .read (src0 + BitVec.ofNat 32 (4 * j)) (w' j) 32) := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hMapEq :
          (List.range i).map (fun j =>
            MmioEvent.read (src0 + BitVec.ofNat 32 (4 * j)) (w' j) 32) =
          (List.range i).map (fun j =>
            MmioEvent.read (src0 + BitVec.ofNat 32 (4 * j)) (w j) 32) := by
        apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
        dsimp only [w']; simp [show j ≠ i by omega]
      rw [hMapEq]; dsimp only [w']; simp only [↓reduceIte]
      exact hasOrderedMmio_join_vr hOrd (hasOrderedMmio_singleton_vr _)
    let nxtW : Nat → BitVec 32 := fun j => if j < i + 1 then w' j else dstInit j
    have hMc : sc.mach.data.dmem =⋆ (CryptoRegionV2.word dst 16 nxtW).asSep ⋆ frDst := by
      rw [hDc, hDb]; have hU := (cryptoMemV2_mk1_unmatch hMa1).2
      rw [wordRegionV2_congr dst 16 (fun j => if j == i then wi else curW j) nxtW (fun j _ => by
        dsimp only [curW, w', nxtW]; by_cases hj : j = i
        · subst hj; simp
        · simp [hj, show j < i + 1 ↔ j < i by omega])] at hU
      exact hU
    have hCalA : rfCalleeRegs sa.mach.data.regs = { cal0 with s0 := src0 } := by
      have hEq : rfCalleeRegs (s.mach.data.regs.set .a5 wi) = rfCalleeRegs s.mach.data.regs := rfl
      exact hEq.trans hCI
    have hLogC : sc.mmioLog = (.read addrI wi 32 :: evs) ++ st.mmioLog := by
      rw [hLc, hLb, hLa1]; dsimp only [sa, mkNextState]; rw [hL]; rfl
    refine ⟨_, sc, ((boot0Steps_one hLw).trans (hBa1.trans hBb)).trans (boot0Steps_one hSc), w',
      .read addrI wi 32 :: evs, by omega, hLogC, hEvsEq',
      hOrd', by rw [hPc', hUlt]; by_cases hlt : i + 1 < 16 <;> simp [hlt] <;> rfl,
      by rw [hRc]; exact hA2b, by rw [hRc]; exact hA3b,
      by rw [hRc]; exact h4b.trans ((hRa1 .a4).1.trans ((hSaNe (by decide)).trans h4)),
      by rw [hRc]; exact h7b.trans ((hRa1 .a7).1.trans ((hSaNe (by decide)).trans h7)),
      by rw [hRc]; exact hT6b,
      by rw [hRc]; exact hSpb.trans ((hRa1 .sp).1.trans ((hSaNe (by decide)).trans hSpI)),
      by rw [hRc]; exact hRb.trans ((hRa1 .ra).1.trans ((hSaNe (by decide)).trans hRaI)),
      by rw [hRc]; exact hCb.trans ((calleeRegs_rf_eq hRa1 rfl).trans hCalA),
      hDc ▸ hLyb, hMc⟩
  obtain ⟨kLp, s9, hBLp, w, evs, _, hL9, hEvsEq9, hOrd9, hP9, _, hA3_9, hA4_9, hA7_9, _, hSp9, hRa9,
    hCal9, hLy9, hM9⟩ :=
    boot0Loop_iter_vr hStep 16 0 s8 (by omega)
      ⟨dstInit, [], by omega, by simpa using hL18, rfl, trivial, by rw [hP8]; rfl,
       by rw [hA2_8]; exact (BitVec.add_zero _).symm,
       hA3_8, hA4_8, hA7_8, by rw [hT6_8]; exact (BitVec.add_zero _).symm,
       hSp8, hRa8, hCal8, hLy8, by
         rw [hD18, wordRegionV2_congr dst 16 _ dstInit (fun j _ => by simp)]
         exact sep_rw (by dsimp only [frSp, frDst]; ac_rfl) hM1s⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP9
  -- Epilogue (`tr_m0_ep1` + `BLTU a3, a4` not taken + `tr_m0_ep2` + `ret`)
  let rf9 := s9.mach.data.regs
  obtain ⟨s10, hB10, hL10, hP10, hD10, hLy10, _, _, _, h3_10, h4_10, _, _, _, _, hR_10,
    hSp_10, hC_10⟩ :=
    symV2W_alu_snap env tr_m0_ep1 hT.2.2.2.2.2.2.1 rfl 0x60013ece#32
      { rfAluSnap rf9 with
        a1 := rf9.X8 + rf9.X14, a2 := rf9.X17 &&& 3#32, a4 := rf9.X13 + (rf9.X17 &&& 3#32) }
      hP9 hLy9 rfl
  obtain ⟨s11, hS11, hL11, hP11, hR11, hD11⟩ :=
    boot0Step_bltu env hP10 hBr.2.2.2.2.2.2.1 (by decide)
  have hBr11 : (s10.mach.data.regs.get .a3).ult (s10.mach.data.regs.get .a4) = false := by
    rw [h3_10.trans hA3_9, h4_10]
    change (dst + 64#32).ult (rf9.get .a3 + (rf9.get .a7 &&& 3#32)) = false
    rw [hA3_9, hA7_9]; simp [BitVec.ult_eq_decide]
  simp only [hBr11, Bool.false_eq_true, ↓reduceIte] at hP11
  let rf11 := s11.mach.data.regs
  let r11 := mkCryptoRegsV2 rf11 [(.sp, .ptr 0 spBase 0#32)]
  have hAg11 : r11.agrees ⟨.word spBase 4 stW1, .empty, .empty, .empty, .empty, .empty⟩ rf11 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by simp,
      (by dsimp only [rf11]; rw [hR11]; exact hSp_10.trans (hSp9.trans (BitVec.add_zero _).symm)),
      rfl⟩
  let frW := (CryptoRegionV2.word dst 16 w).asSep ⋆ frame
  have hM11 : s11.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stW1).asSep ⋆ frW := by
    rw [hD11, hD10]
    rw [wordRegionV2_congr dst 16 (fun j => if j < 16 then w j else dstInit j) w
      (fun j hj => by simp [hj])] at hM9
    exact sep_rw (by dsimp only [frDst, frW]; ac_rfl) hM9
  obtain ⟨s12, hB12, hL12, hP12, hM12, hLy12, _, _, _, _, _, _, _, _, _, hR_12, hSp_12, hC_12⟩ :=
    symV2W_mk1_snap env tr_m0_ep2 hT.2.2.2.2.2.2.2
      (r0 := .word spBase 4 stW1) (r1 := .word spBase 4 stW1) (frame := frW) 0x60013ef2#32
      { rfAluSnap rf11 with
        sp := spBase + (0#32 + 16#32), cal := { rfCalleeRegs rf11 with s0 := rf0.get .s0 } }
      hP11 hAg11 ⟨hSpAl, Nat.le_of_lt hSpNW⟩ hM11 hSpSr (hD11 ▸ hLy10) rfl
  have hRa12 : s12.mach.data.regs.get .ra = ra :=
    hR_12.trans (get_eq_of_rf hR11 (hR_10.trans hRa9))
  have hCal12 : rfCalleeRegs s12.mach.data.regs = cal0 := by
    rw [hC_12]; have h11 : rfCalleeRegs rf11 = { cal0 with s0 := src0 } :=
      cal_eq_of_rf hR11 (hC_10.trans hCal9)
    rw [h11]; rfl
  obtain ⟨s13, hS13, hL13, hP13, hR13, hD13⟩ :=
    boot0Step_ret env hP12 hRa12 hRaAl hBr.2.2.2.2.2.2.2
  have hAllB := (((((((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)).trans
    hB5).trans (boot0Steps_one hS6)).trans (boot0Steps_one hS7)).trans hB8).trans
    (((hBLp.trans hB10).trans (boot0Steps_one hS11)).trans (hB12.trans (boot0Steps_one hS13)))
  exact ⟨_, s13, stW1, w, evs, hAllB, hL13.trans (hL12.trans (hL11.trans (hL10.trans hL9))),
    hEvsEq9, hOrd9, hP13, by rw [hR13, hSp_12]; simp,
    calleeRegs_to_forall (cal_eq_of_rf hR13 hCal12), hD13 ▸ hLy12,
    by rw [hD13]; exact sep_rw (by dsimp only [frW]; ac_rfl) hM12⟩

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memset_zero_any'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memset_zero_any

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_m0_to_sram_64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_m0_to_sram_64

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
