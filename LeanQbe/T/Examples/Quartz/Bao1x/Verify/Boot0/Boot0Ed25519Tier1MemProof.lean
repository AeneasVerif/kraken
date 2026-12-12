/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519SqProof

/-!
# Phase-2B Tier-1 Machine-Code Verification of Ed25519 Primitives in `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom RV32IMC machine-code
proofs directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. `bao1xBoot0_memset_aligned_correct` (`0x6001_3dfc`, aligned word-fill fast path)
2. `bao1xBoot0_memcpy_aligned_correct` (`0x6001_3df4`, aligned word-copy fast path)
3. `bao1xBoot0_fe2625_to_bytes_correct` (`0x6000_f124`, 180 insns → canonical 32B LE mod `p25519`)
4. `bao1xBoot0_fe2625_ct_eq_correct` (`0x6000_f0ac`, 43 insns → fixed-step-count / branchless eq)
5. `bao1xBoot0_completedPoint_as_projective_correct` (`0x6001_0db8`, 27 insns, via `FeMulContract`)
6. `bao1xBoot0_completedPoint_as_extended_correct` (`0x6001_0f6a`, 37 insns, via `FeMulContract`)
7. `bao1xBoot0_fe2625_pow2k_correct` (`0x6001_0578`, 34 insns, `k ≥ 2`, via `FeSqInternalContract`)
8. `bao1xBoot0_fe2625_pow22501_correct` (`0x6001_03ee`, 132 insns → `(x^(2^250 - 1), x^11) mod p`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Entry PCs, Modular Tier-2 Contracts, & Verified Machine-Code Traces -/

@[expose] public def PC_FE2625_CT_EQ        : BitVec 32 := 0x6000_f0ac#32
@[expose] public def PC_FE2625_TO_BYTES     : BitVec 32 := 0x6000_f124#32
@[expose] public def PC_FE2625_MUL          : BitVec 32 := 0x6000_f630#32
@[expose] public def PC_FE2625_POW22501     : BitVec 32 := 0x6001_03ee#32
@[expose] public def PC_FE2625_POW2K        : BitVec 32 := 0x6001_0578#32
@[expose] public def PC_FE2625_SQ_INTERNAL  : BitVec 32 := 0x6001_05d2#32
@[expose] public def PC_COMPLETED_AS_PROJ   : BitVec 32 := 0x6001_0db8#32
@[expose] public def PC_COMPLETED_AS_EXT    : BitVec 32 := 0x6001_0f6a#32

/-- Callee-saved register list for RV32I/E ABI preservation checks (`s0..s11`). -/
@[expose] public def rvCalleeSaved : List Reg :=
  [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]

/-- **Modular `FieldElement2625::mul` Contract (`0x6000_f630`):**
Instantiated directly by Tier-2 `Boot0Ed25519MulProof` without changing Tier-1 proofs. -/
public structure FeMulContract (env : MmioEnv 32) where
  stackWords : Nat
  sound : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut pA pB : BitVec 32)
      (stackW outInit aW bW : Nat → BitVec 32) (ra : BitVec 32),
    st.mach.pc = pc64 PC_FE2625_MUL →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = pOut → st.mach.data.regs.get .a1 = pA →
    st.mach.data.regs.get .a2 = pB → st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (CryptoRegionV2.word spBase stackWords stackW).Valid →
    (CryptoRegionV2.word pOut 10 outInit).Valid →
    (CryptoRegionV2.word pA 10 aW).Valid → (CryptoRegionV2.word pB 10 bW).Valid →
    Fe2625TightBound (fun i => aW i.val) → Fe2625TightBound (fun i => bW i.val) →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      (CryptoRegionV2.word pOut 10 outInit).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        (CryptoRegionV2.word pOut 10 outW).asSep ⋆
        (CryptoRegionV2.word pA 10 aW).asSep ⋆
        (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) ∧
      fe2625Val (fun i => outW i.val) % p25519 =
        (fe2625Val (fun i => aW i.val) * fe2625Val (fun i => bW i.val)) % p25519 ∧
      Fe2625TightBound (fun i => outW i.val)

/-- **Modular `FieldElement2625::square_internal` Contract (`0x6001_05d2`):**
Instantiated directly by Tier-2 `Boot0Ed25519SqProof` without changing Tier-1 proofs. -/
public structure FeSqInternalContract (env : MmioEnv 32) where
  stackWords : Nat
  hStackGe : 8 ≤ stackWords
  sound : ∀ (st : MmioState 32) (frame : Mem 32 → Prop)
      (spBase pOut64 pIn : BitVec 32)
      (stackW outInit inW : Nat → BitVec 32) (ra : BitVec 32),
    st.mach.pc = pc64 PC_FE2625_SQ_INTERNAL →
    st.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) →
    st.mach.data.regs.get .a0 = pOut64 → st.mach.data.regs.get .a1 = pIn →
    st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
    (CryptoRegionV2.word spBase stackWords stackW).Valid →
    (CryptoRegionV2.word pOut64 20 outInit).Valid →
    (CryptoRegionV2.word pIn 10 inW).Valid →
    Fe2625TightBound (fun i => inW i.val) →
    (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase stackWords stackW).asSep ⋆
      (CryptoRegionV2.word pOut64 20 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) →
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32) (L : Fin 10 → BitVec 64),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 (4 * stackWords) ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase stackWords stackW').asSep ⋆
        (CryptoRegionV2.word pOut64 20 outW).asSep ⋆
        (CryptoRegionV2.word pIn 10 inW).asSep ⋆ frame) ∧
      (∀ i : Fin 10, outW (2 * i.val) = u64Lo (L i)) ∧
      (∀ i : Fin 10, outW (2 * i.val + 1) = u64Hi (L i)) ∧
      (∀ i : Fin 10, (L i).toNat < 2 ^ 60) ∧
      fe2625Val64 L % p25519 =
        (fe2625Val (fun i => inW i.val) * fe2625Val (fun i => inW i.val)) % p25519

private noncomputable def tr_bb : List (BitVec 32 × Nat × Operation) := [
  (0x6000df28#32, 2, .ADDI .sp .sp (.int64 (-16))),
  (0x6000df2a#32, 4, .SB .a0 ⟨.sp, (.int64 15)⟩), (0x6000df2e#32, 4, .LBU .a0 ⟨.sp, (.int64 15)⟩),
  (0x6000df32#32, 2, .ADDI .sp .sp (.int64 16))
]
private theorem chk_bb : boot0CheckTrace tr_bb := by decide
private theorem boot0_bb_ret :
    boot0FetchDecode 0x6000df34#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private noncomputable def tr_memset_p1 : List (BitVec 32 × Nat × Operation) := [
  (0x60013dfc#32, 2, .ADDI .a3 .x0 (.int64 16))
]
private noncomputable def tr_memset_p2 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e02#32, 4, .SUB .a3 .x0 .a0), (0x60013e06#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e0a#32, 4, .ADD .a4 .a0 .a6)
]
private noncomputable def tr_memset_p3 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e20#32, 4, .SUB .a2 .a2 .a6), (0x60013e24#32, 4, .ANDI .a3 .a2 (.int64 (-4))),
  (0x60013e28#32, 2, .ADD .a3 .a3 .a4)
]
private noncomputable def tr_memset_p4 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e2e#32, 4, .ANDI .a6 .a1 (.int64 255)), (0x60013e32#32, 4, .LUI .a5 (.int64 0x1010)),
  (0x60013e36#32, 4, .ADDI .a5 .a5 (.int64 257)), (0x60013e3a#32, 4, .MUL .a5 .a6 .a5)
]
private noncomputable def tr_memset_wloop : List (BitVec 32 × Nat × Operation) := [
  (0x60013e3e#32, 2, .SW .a5 ⟨.a4, (.int64 0)⟩), (0x60013e40#32, 2, .ADDI .a4 .a4 (.int64 4))
]
private noncomputable def tr_memset_epil : List (BitVec 32 × Nat × Operation) := [
  (0x60013e46#32, 2, .ANDI .a2 .a2 (.int64 3)), (0x60013e48#32, 4, .ADD .a4 .a3 .a2)
]
private noncomputable def tr_memcpy_p1 : List (BitVec 32 × Nat × Operation) := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0x0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116))
]
private noncomputable def tr_memcpy_p2 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, (.int64 12)⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))
]
private noncomputable def tr_memcpy_p3 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)
]
private noncomputable def tr_memcpy_p4 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)
]
private noncomputable def tr_memcpy_p5 : List (BitVec 32 × Nat × Operation) := [
  (0x60013eb2#32, 2, .ADD .a2 .x0 .s0)
]
private noncomputable def tr_memcpy_wloop : List (BitVec 32 × Nat × Operation) := [
  (0x60013eb4#32, 2, .LW .a5 ⟨.a2, (.int64 0)⟩), (0x60013eb6#32, 4, .SW .a5 ⟨.t6, (.int64 0)⟩),
  (0x60013eba#32, 2, .ADDI .t6 .t6 (.int64 4)), (0x60013ebc#32, 2, .ADDI .a2 .a2 (.int64 4))
]
private noncomputable def tr_memcpy_epil1 : List (BitVec 32 × Nat × Operation) := [
  (0x60013ec2#32, 4, .ADD .a1 .s0 .a4), (0x60013ec6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013eca#32, 4, .ADD .a4 .a3 .a2)
]
private noncomputable def tr_memcpy_epil2 : List (BitVec 32 × Nat × Operation) := [
  (0x60013ed2#32, 2, .JAL .x0 (.int64 28))
]
private noncomputable def tr_memcpy_epil3 : List (BitVec 32 × Nat × Operation) := [
  (0x60013eee#32, 2, .LW .s0 ⟨.sp, (.int64 12)⟩), (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))
]

private theorem chk_memset_p1 : boot0CheckTrace tr_memset_p1 := by decide
private theorem chk_memset_p2 : boot0CheckTrace tr_memset_p2 := by decide
private theorem chk_memset_p3 : boot0CheckTrace tr_memset_p3 := by decide
private theorem chk_memset_p4 : boot0CheckTrace tr_memset_p4 := by decide
private theorem chk_memset_wloop : boot0CheckTrace tr_memset_wloop := by decide
private theorem chk_memset_epil : boot0CheckTrace tr_memset_epil := by decide
private theorem chk_memcpy_p1 : boot0CheckTrace tr_memcpy_p1 := by decide
private theorem chk_memcpy_p2 : boot0CheckTrace tr_memcpy_p2 := by decide
private theorem chk_memcpy_p3 : boot0CheckTrace tr_memcpy_p3 := by decide
private theorem chk_memcpy_p4 : boot0CheckTrace tr_memcpy_p4 := by decide
private theorem chk_memcpy_p5 : boot0CheckTrace tr_memcpy_p5 := by decide
private theorem chk_memcpy_wloop : boot0CheckTrace tr_memcpy_wloop := by decide
private theorem chk_memcpy_epil1 : boot0CheckTrace tr_memcpy_epil1 := by decide
private theorem chk_memcpy_epil2 : boot0CheckTrace tr_memcpy_epil2 := by decide
private theorem chk_memcpy_epil3 : boot0CheckTrace tr_memcpy_epil3 := by decide

private theorem boot0_memset_bltu_3dfe :
    boot0FetchDecode 0x60013dfe#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 94)⟩) := by decide
private theorem boot0_memset_bgeu_3e0e :
    boot0FetchDecode 0x60013e0e#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 18)⟩) := by decide
private theorem boot0_memset_bgeu_3e2a :
    boot0FetchDecode 0x60013e2a#32 = some (4, ⟨.BGEU .a4 .a3 (.int64 28)⟩) := by decide
private theorem boot0_memset_bltu_3e42 :
    boot0FetchDecode 0x60013e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩) := by decide
private theorem boot0_memset_bgeu_3e4c :
    boot0FetchDecode 0x60013e4c#32 = some (4, ⟨.BGEU .a3 .a4 (.int64 14)⟩) := by decide
private theorem boot0_memset_ret_3e5a :
    boot0FetchDecode 0x60013e5a#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_memcpy_bltu_3e6e :
    boot0FetchDecode 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) := by decide
private theorem boot0_memcpy_bgeu_3e7e :
    boot0FetchDecode 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) := by decide
private theorem boot0_memcpy_bnez_3eac :
    boot0FetchDecode 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) := by decide
private theorem boot0_memcpy_bgeu_3eae :
    boot0FetchDecode 0x60013eae#32 = some (4, ⟨.BGEU .t6 .a3 (.int64 20)⟩) := by decide
private theorem boot0_memcpy_bltu_3ebe :
    boot0FetchDecode 0x60013ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) := by decide
private theorem boot0_memcpy_bltu_3ece :
    boot0FetchDecode 0x60013ece#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 16)⟩) := by decide
private theorem boot0_memcpy_ret_3ef2 :
    boot0FetchDecode 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-! ## 2. Helper Lemmas, Framed `subtle::black_box`, `memset`, & `memcpy` -/

public theorem symV2_ckpt {α : Type} (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {cs0 : CryptoSymStateV2} {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0)
    (hRun : (cryptoSymTraceV2 tr cs0).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      cs1.Matches frame st1 ∧ summary cs1 = exp :=
  cryptoSymTraceV2_checkpoint env tr hChk cs0 frame st0 summary exp hMatch hRun

public structure CalleeRegs where
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32

@[expose] public def getCalleeRegs (cr : CryptoRegsV2) : CalleeRegs :=
  { s0 := (cr.get .s0).eval, s1 := (cr.get .s1).eval, s2 := (cr.get .s2).eval,
    s3 := (cr.get .s3).eval, s4 := (cr.get .s4).eval, s5 := (cr.get .s5).eval,
    s6 := (cr.get .s6).eval, s7 := (cr.get .s7).eval, s8 := (cr.get .s8).eval,
    s9 := (cr.get .s9).eval, s10 := (cr.get .s10).eval, s11 := (cr.get .s11).eval }

@[expose] public def rfCalleeRegs (rf : RegFile 32) : CalleeRegs :=
  { s0 := rf.X8, s1 := rf.X9, s2 := rf.X18, s3 := rf.X19, s4 := rf.X20, s5 := rf.X21,
    s6 := rf.X22, s7 := rf.X23, s8 := rf.X24, s9 := rf.X25, s10 := rf.X26, s11 := rf.X27 }

public theorem calleeRegs_rf_eq {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    {tgt : CalleeRegs} (hAg : cr.agrees m rf) (hEq : getCalleeRegs cr = tgt) :
    rfCalleeRegs rf = tgt := by
  cases tgt
  have h0 := (hAg .s0).1.trans (congrArg CalleeRegs.s0 hEq)
  have h1 := (hAg .s1).1.trans (congrArg CalleeRegs.s1 hEq)
  have h2 := (hAg .s2).1.trans (congrArg CalleeRegs.s2 hEq)
  have h3 := (hAg .s3).1.trans (congrArg CalleeRegs.s3 hEq)
  have h4 := (hAg .s4).1.trans (congrArg CalleeRegs.s4 hEq)
  have h5 := (hAg .s5).1.trans (congrArg CalleeRegs.s5 hEq)
  have h6 := (hAg .s6).1.trans (congrArg CalleeRegs.s6 hEq)
  have h7 := (hAg .s7).1.trans (congrArg CalleeRegs.s7 hEq)
  have h8 := (hAg .s8).1.trans (congrArg CalleeRegs.s8 hEq)
  have h9 := (hAg .s9).1.trans (congrArg CalleeRegs.s9 hEq)
  have h10 := (hAg .s10).1.trans (congrArg CalleeRegs.s10 hEq)
  have h11 := (hAg .s11).1.trans (congrArg CalleeRegs.s11 hEq)
  unfold rfCalleeRegs; dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  change CalleeRegs.mk (rf.get .s0) (rf.get .s1) (rf.get .s2) (rf.get .s3) (rf.get .s4)
    (rf.get .s5) (rf.get .s6) (rf.get .s7) (rf.get .s8) (rf.get .s9) (rf.get .s10)
    (rf.get .s11) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

public theorem calleeRegs_to_forall {rf1 rf2 : RegFile 32}
    (hEq : rfCalleeRegs rf1 = rfCalleeRegs rf2) :
    ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r := by
  intro r hr
  simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg CalleeRegs.s0 hEq
  · exact congrArg CalleeRegs.s1 hEq
  · exact congrArg CalleeRegs.s2 hEq
  · exact congrArg CalleeRegs.s3 hEq
  · exact congrArg CalleeRegs.s4 hEq
  · exact congrArg CalleeRegs.s5 hEq
  · exact congrArg CalleeRegs.s6 hEq
  · exact congrArg CalleeRegs.s7 hEq
  · exact congrArg CalleeRegs.s8 hEq
  · exact congrArg CalleeRegs.s9 hEq
  · exact congrArg CalleeRegs.s10 hEq
  · exact congrArg CalleeRegs.s11 hEq

public theorem calleeRegs_eq_of_agrees {m : CryptoMemV2} {cr : CryptoRegsV2}
    {rf1 rf2 : RegFile 32} (hAg : cr.agrees m rf1) (hEq : getCalleeRegs cr = rfCalleeRegs rf2) :
    ∀ r ∈ rvCalleeSaved, rf1.get r = rf2.get r :=
  calleeRegs_to_forall (calleeRegs_rf_eq hAg hEq)

public theorem boot0Steps_one {env : MmioEnv 32} {s1 s2 : MmioState 32}
    (h : Boot0Step env s1 s2) : Boot0Steps env 1 s1 s2 :=
  MmioByteSteps.step h (MmioByteSteps.refl _)

private theorem rquad_ws {α : Type} (q : RQuad) (i : Nat) (v : RVal) (k : RQuad → α) :
    q.withSet i v k = k (q.set i v) := by
  cases q; match i with | 0 | 1 | 2 | _ + 3 => rfl

private theorem rbank_ws {α : Type} (b : RBank16) (i : Nat) (v : RVal) (k : RBank16 → α) :
    b.withSet i v k = k (b.set i v) := by
  cases b; dsimp only [RBank16.withSet, RBank16.set]
  split
  · rw [rquad_ws, rquad_ws]; rfl
  · split
    · rw [rquad_ws, rquad_ws]; rfl
    · split
      · rw [rquad_ws, rquad_ws]; rfl
      · rw [rquad_ws, rquad_ws]; rfl

private theorem cregs_ws {α : Type} (cr : CryptoRegsV2) (r : Reg) (v : RVal)
    (k : CryptoRegsV2 → α) : cr.withSet r v k = k (cr.set r v) := by
  dsimp only [CryptoRegsV2.withSet, CryptoRegsV2.set]
  split
  · rfl
  · cases cr; split <;> (rw [rbank_ws, rbank_ws]; rfl)

private theorem cmem_ws {α : Type} (m : CryptoMemV2) (tag : Nat) (r : CryptoRegionV2)
    (k : CryptoMemV2 → α) : m.withSet tag r k = k (m.set tag r) := by
  cases m; match tag with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

public theorem mem_matches_cast {m1 m2 : CryptoMemV2} {frame : Mem 32 → Prop}
    {dmem : Mem 32} (hEq : m1 = m2) (h : m1.Matches frame dmem) : m2.Matches frame dmem :=
  hEq ▸ h

public theorem symV2_cons {pc : BitVec 32} {sz : Nat} {op : Operation}
    {rest : List (BitVec 32 × Nat × Operation)} {cs cs1 cs2 : CryptoSymStateV2}
    (hPc : cs.pc = pc) (h1 : cryptoSymOpV2 sz op cs = some cs1)
    (h2 : cryptoSymTraceV2 rest cs1 = some cs2) :
    cryptoSymTraceV2 ((pc, sz, op) :: rest) cs = some cs2 := by
  cases cs; dsimp only at hPc; subst hPc
  unfold cryptoSymTraceV2; simp only [beq_self_eq_true, ↓reduceIte]; rw [h1]; exact h2

public theorem symV2_lw0_word (sz : Nat) (rd breg : Reg) (cpc base : BitVec 32)
    (tag nWords : Nat) (words : Nat → BitVec 32) (off : BitVec 32)
    (regs : CryptoRegsV2) (mem : CryptoMemV2)
    (hB : regs.get breg = .ptr tag base off)
    (hG : mem.get tag = some (.word base nWords words))
    (hAl : off.toNat % 4 = 0) (hBnd : off.toNat + 4 ≤ 4 * nWords) :
    cryptoSymOpV2 sz (.LW rd ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz, regs.set rd (.val (words (off.toNat / 4))), mem⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  have hC : ((off.toNat % 4 == 0) && Nat.ble (off.toNat + 4) (4 * nWords)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact ⟨hAl, hBnd⟩
  simp only [hB, hG, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
             BitVec.add_zero, hC, ↓reduceIte]
  rw [cregs_ws]

public theorem symV2_sw0_word (sz : Nat) (rs2 breg : Reg) (cpc base v : BitVec 32)
    (tag nWords : Nat) (words : Nat → BitVec 32) (off : BitVec 32)
    (regs : CryptoRegsV2) (mem : CryptoMemV2)
    (hB : regs.get breg = .ptr tag base off)
    (hV : regs.get rs2 = .val v)
    (hG : mem.get tag = some (.word base nWords words))
    (hAl : off.toNat % 4 = 0) (hBnd : off.toNat + 4 ≤ 4 * nWords) :
    cryptoSymOpV2 sz (.SW rs2 ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz, regs,
        mem.set tag (.word base nWords (fun j => if j == off.toNat / 4 then v else words j))⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  have hC : ((off.toNat % 4 == 0) && Nat.ble (off.toNat + 4) (4 * nWords)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; exact ⟨hAl, hBnd⟩
  simp only [hB, hG, hV, withVal1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
             BitVec.add_zero, hC, ↓reduceIte]
  rw [cmem_ws]

public theorem symV2_lbu0_byte (sz : Nat) (rd breg : Reg) (cpc base : BitVec 32)
    (tag nBytes : Nat) (bytes : Nat → UInt8) (off : BitVec 32)
    (regs : CryptoRegsV2) (mem : CryptoMemV2)
    (hB : regs.get breg = .ptr tag base off)
    (hG : mem.get tag = some (.byte base nBytes bytes))
    (hBnd : off.toNat < nBytes) :
    cryptoSymOpV2 sz (.LBU rd ⟨breg, .int64 0⟩) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz,
        regs.set rd (.val ((bytes off.toNat).toBitVec.zeroExtend 32)), mem⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2 cryptoSymMemV2
  have hC : Nat.blt off.toNat nBytes = true := Nat.blt_eq.mpr hBnd
  simp only [hB, hG, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
             BitVec.add_zero, hC, ↓reduceIte]
  rw [cregs_ws]

public theorem symV2_addi_ptr (sz : Nat) (rd rs1 : Reg) (imm : Int64) (cpc base off : BitVec 32)
    (tag : Nat) (regs : CryptoRegsV2) (mem : CryptoMemV2)
    (hB : regs.get rs1 = .ptr tag base off) :
    cryptoSymOpV2 sz (.ADDI rd rs1 (.int64 imm)) ⟨cpc, regs, mem⟩ =
      some ⟨cpc + BitVec.ofNat 32 sz,
        regs.set rd (.ptr tag base (off + imm.toBitVec.setWidth 32)), mem⟩ := by
  unfold cryptoSymOpV2 cryptoSymAluV2; dsimp only; rw [hB]; dsimp only; rw [cregs_ws]

private theorem bv32_and3_of_mod4 (x : BitVec 32) (h : x.toNat % 4 = 0) :
    x &&& 3#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact h

private theorem bv32_neg_and3_of_mod4 (x : BitVec 32) (h : x.toNat % 4 = 0) :
    (0#32 - x) &&& 3#32 = 0#32 := by
  apply bv32_and3_of_mod4
  rw [BitVec.toNat_sub, BitVec.toNat_zero]
  have hx := x.isLt; omega

private theorem bv32_and_neg4_of_mod4 (x : BitVec 32) (h : x.toNat % 4 = 0) :
    x &&& (-4 : Int64).toBitVec.setWidth 32 = x := by
  have hm : ((-4 : Int64).toBitVec.setWidth 32 : BitVec 32) = ~~~3#32 := by decide
  rw [hm]
  have hAnd0 : x &&& 3#32 = 0#32 := bv32_and3_of_mod4 x h
  have hSplit : (x &&& ~~~3#32) ||| (x &&& 3#32) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
               decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases (3#32 : BitVec 32).getLsbD i <;> rfl
  rw [hAnd0, BitVec.or_zero] at hSplit; exact hSplit

private theorem bv32_ult_iff (a b : BitVec 32) : a.ult b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

private theorem bv32_ult_false_iff (a b : BitVec 32) : a.ult b = false ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

public theorem bv32_add_toNat_noWrap (a b : BitVec 32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv32_ofNat_toNat_lt (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv32_setWidth8_zext32 (x : BitVec 32) :
    (x.setWidth 8).zeroExtend 32 = x &&& 0xff#32 := by
  apply BitVec.eq_of_toNat_eq
  change ((x.setWidth 8).setWidth 32).toNat = (x &&& 0xff#32).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private structure BbCkpt where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  ra : BitVec 32
  callee : CalleeRegs
  mem : CryptoMemV2

/-- Framed `subtle::black_box` (`0x6000_df28`, 5 insns): preserves `sp`, ALL `s0..s11`,
and arbitrary caller memory `frame`. -/
public theorem subtle_black_box_framed (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase : BitVec 32) (stackBytes : Nat → UInt8) (x ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SUBTLE_BLACK_BOX)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = x)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hVal : (CryptoRegionV2.byte spBase 16 stackBytes).Valid)
    (hMem : (st.mach.data.dmem =⋆ (CryptoRegionV2.byte spBase 16 stackBytes).asSep ⋆ frame)) :
    ∃ (st' : MmioState 32) (stackBytes' : Nat → UInt8),
      Boot0Steps env 5 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      st'.mach.data.regs.get .a0 = x &&& 0xff#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte spBase 16 stackBytes').asSep ⋆ frame) := by
  let m0 : CryptoMemV2 := ⟨.byte spBase 16 stackBytes, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 spBase 16#32), (.a0, .val x), (.ra, .val ra)]
  have hAg : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let b1 : Nat → UInt8 := fun j => if j == 15 then UInt8.ofBitVec (x.setWidth 8) else stackBytes j
  let m1 : CryptoMemV2 := ⟨.byte spBase 16 b1, .empty, .empty, .empty, .empty, .empty⟩
  let sum : CryptoSymStateV2 → BbCkpt := fun cs =>
    { pc := cs.pc, sp := (cs.regs.get .sp).eval, a0 := (cs.regs.get .a0).eval,
      ra := (cs.regs.get .ra).eval, callee := getCalleeRegs cs.regs, mem := cs.mem }
  let exp : BbCkpt :=
    { pc := 0x6000df34#32, sp := spBase + 16#32, a0 := (x.setWidth 8).zeroExtend 32,
      ra := ra, callee := rfCalleeRegs st.mach.data.regs, mem := m1 }
  obtain ⟨cs4, st4, hB4, hLog4, ⟨hPc4, hReg4, hMem4⟩, hEq4⟩ :=
    symV2_ckpt env tr_bb chk_bb
      (cs0 := ⟨PC_SUBTLE_BLACK_BOX, r0, m0⟩) sum exp
      ⟨hPc, hAg, cryptoMemV2_mk1_matches hVal hMem⟩ rfl
  have hPc4' : st4.mach.pc = pc64 0x6000df34#32 :=
    hPc4.trans (congrArg pc64 (congrArg BbCkpt.pc hEq4))
  have hRa4 : st4.mach.data.regs.get .ra = ra := (hReg4 .ra).1.trans (congrArg BbCkpt.ra hEq4)
  obtain ⟨st5, hRet, hLog5, hPc5, hRegs5, hMem5⟩ :=
    boot0Step_ret env hPc4' hRa4 hRaAl boot0_bb_ret
  refine ⟨st5, b1, hB4.trans (boot0Steps_one hRet), hLog5.trans hLog4, hPc5, ?_, ?_, ?_, ?_⟩
  · rw [hRegs5]; exact (hReg4 .sp).1.trans (congrArg BbCkpt.sp hEq4)
  · rw [hRegs5]
    exact ((hReg4 .a0).1.trans (congrArg BbCkpt.a0 hEq4)).trans (bv32_setWidth8_zext32 x)
  · intro r hr; rw [hRegs5]
    exact calleeRegs_eq_of_agrees hReg4 (congrArg BbCkpt.callee hEq4) r hr
  · rw [hMem5]
    exact (cryptoMemV2_mk1_unmatch (mem_matches_cast (congrArg BbCkpt.mem hEq4) hMem4)).2

public theorem boot0Steps_loop_bdd {env : MmioEnv 32} (bound : Nat)
    (Inv : Nat → MmioState 32 → Prop)
    (hStep : ∀ i s, Inv i s → i < bound →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s') :
    ∀ m i s, i + m ≤ bound → Inv i s →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + m) s'
  | 0, _, s, _, hi => ⟨0, s, MmioByteSteps.refl _, rfl, hi⟩
  | m + 1, i, s, hle, hi => by
    obtain ⟨k1, s1, hB1, hL1, hI1⟩ := hStep i s hi (by omega)
    obtain ⟨k2, s2, hB2, hL2, hI2⟩ :=
      boot0Steps_loop_bdd bound Inv hStep m (i + 1) s1 (by omega) hI1
    rw [show i + 1 + m = i + (m + 1) by omega] at hI2
    exact ⟨k1 + k2, s2, hB1.trans hB2, hL2.trans hL1, hI2⟩

private structure MemsetCkpt where
  pc : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  ra : BitVec 32
  sp : BitVec 32
  callee : CalleeRegs
  mem : CryptoMemV2

private noncomputable def getMemsetCkpt (cs : CryptoSymStateV2) : MemsetCkpt :=
  { pc := cs.pc, a0 := (cs.regs.get .a0).eval, a1 := (cs.regs.get .a1).eval,
    a2 := (cs.regs.get .a2).eval, a3 := (cs.regs.get .a3).eval, a4 := (cs.regs.get .a4).eval,
    a5 := (cs.regs.get .a5).eval, a6 := (cs.regs.get .a6).eval, ra := (cs.regs.get .ra).eval,
    sp := (cs.regs.get .sp).eval, callee := getCalleeRegs cs.regs, mem := cs.mem }

private theorem memset_seg (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {m : CryptoMemV2} {frame : Mem 32 → Prop}
    {st0 : MmioState 32} (hPc : st0.mach.pc = pc64 pc0) (hM : m.Matches frame st0.mach.data.dmem)
    (pc1 a0 a1 a2 a3 a4 a5 a6 ra sp : BitVec 32) (cal : CalleeRegs) (m1 : CryptoMemV2)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, CryptoRegsV2.ofRegFile st0.mach.data.regs, m⟩).map
      getMemsetCkpt = some ⟨pc1, a0, a1, a2, a3, a4, a5, a6, ra, sp, cal, m1⟩) :
    ∃ st1, Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 pc1 ∧ m1.Matches frame st1.mach.data.dmem ∧
      st1.mach.data.regs.get .a0 = a0 ∧ st1.mach.data.regs.get .a1 = a1 ∧
      st1.mach.data.regs.get .a2 = a2 ∧ st1.mach.data.regs.get .a3 = a3 ∧
      st1.mach.data.regs.get .a4 = a4 ∧ st1.mach.data.regs.get .a5 = a5 ∧
      st1.mach.data.regs.get .a6 = a6 ∧ st1.mach.data.regs.get .ra = ra ∧
      st1.mach.data.regs.get .sp = sp ∧ rfCalleeRegs st1.mach.data.regs = cal := by
  obtain ⟨_, st1, hB, hL, ⟨hP, hR, hMe⟩, hEq⟩ :=
    symV2_ckpt env tr hChk getMemsetCkpt ⟨pc1, a0, a1, a2, a3, a4, a5, a6, ra, sp, cal, m1⟩
      ⟨hPc, CryptoRegsV2.ofRegFile_agrees m _, hM⟩ hRun
  exact ⟨st1, hB, hL, hP.trans (congrArg pc64 (congrArg MemsetCkpt.pc hEq)),
    mem_matches_cast (congrArg MemsetCkpt.mem hEq) hMe,
    (hR .a0).1.trans (congrArg MemsetCkpt.a0 hEq), (hR .a1).1.trans (congrArg MemsetCkpt.a1 hEq),
    (hR .a2).1.trans (congrArg MemsetCkpt.a2 hEq), (hR .a3).1.trans (congrArg MemsetCkpt.a3 hEq),
    (hR .a4).1.trans (congrArg MemsetCkpt.a4 hEq), (hR .a5).1.trans (congrArg MemsetCkpt.a5 hEq),
    (hR .a6).1.trans (congrArg MemsetCkpt.a6 hEq), (hR .ra).1.trans (congrArg MemsetCkpt.ra hEq),
    (hR .sp).1.trans (congrArg MemsetCkpt.sp hEq),
    calleeRegs_rf_eq hR (congrArg MemsetCkpt.callee hEq)⟩

/-- **Machine-Code Proof of `memset` (`0x6001_3dfc`, Aligned Word-Fill Fast Path) on
`bao1x-boot0.img`:**
For any 4-byte-aligned buffer `[dst, dst + 4 * nWords)` with `4 ≤ nWords` and no 32-bit
wraparound, executes `Boot0Steps` with ZERO MMIO events and ZERO stack usage, writes
`(c &&& 255#32) * 0x01010101#32` to every word `0 ≤ i < nWords`, returns `a0 = dst` to `ra`,
and preserves `sp` and ALL callee-saved registers `s0..s11`. -/
public theorem bao1xBoot0_memset_aligned_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (dst c ra : BitVec 32) (nWords : Nat) (initW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_MEMSET)
    (hA0 : st.mach.data.regs.get .a0 = dst)
    (hA1 : st.mach.data.regs.get .a1 = c)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nWords))
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hNGe : 4 ≤ nWords) (hAl : dst.toNat % 4 = 0)
    (hNoWrap : dst.toNat + 4 * nWords < 2 ^ 32)
    (hMem : (st.mach.data.dmem =⋆ (CryptoRegionV2.word dst nWords initW).asSep ⋆ frame)) :
    let fillWord : BitVec 32 := (c &&& 255#32) * 0x01010101#32
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .a0 = dst ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word dst nWords (fun _ => fillWord)).asSep ⋆ frame) := by
  intro fillWord
  have hN4Lt : 4 * nWords < 2 ^ 32 := by omega
  have hVal : (CryptoRegionV2.word dst nWords initW).Valid := ⟨hAl, by omega⟩
  let m0 : CryptoMemV2 := ⟨.word dst nWords initW, .empty, .empty, .empty, .empty, .empty⟩
  let rf0 := st.mach.data.regs; let sp0 := rf0.get .sp
  -- 1. p1 + BLTU (not taken)
  obtain ⟨st1, hB1, hL1, hPc1, hM1, h1A0, h1A1, h1A2, h1A3, _, _, _, h1Ra, h1Sp, h1Cal⟩ :=
    memset_seg env tr_memset_p1 chk_memset_p1 hPc (cryptoMemV2_mk1_matches hVal hMem)
      0x60013dfe#32 rf0.X10 rf0.X11 rf0.X12 16#32 rf0.X14 rf0.X15 rf0.X16 rf0.X1 rf0.X2
      (rfCalleeRegs rf0) m0 rfl
  obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ :=
    boot0Step_bltu env hPc1 boot0_memset_bltu_3dfe (by decide)
  have hBr2 : (st1.mach.data.regs.get .a2).ult (st1.mach.data.regs.get .a3) = false := by
    rw [h1A2, show rf0.X12 = BitVec.ofNat 32 (4 * nWords) from hA2, h1A3,
        bv32_ult_false_iff, bv32_ofNat_toNat_lt _ hN4Lt]; change 16 ≤ 4 * nWords; omega
  simp only [hBr2, Bool.false_eq_true, ↓reduceIte] at hPc2
  -- 2. p2 + BGEU (taken -> 0x60013e20)
  let rf2 := st2.mach.data.regs
  obtain ⟨st3, hB3, hL3, hPc3, hM3, h3A0, h3A1, h3A2, _, h3A4, _, h3A6, h3Ra, h3Sp, h3Cal⟩ :=
    memset_seg env tr_memset_p2 chk_memset_p2 hPc2 (by rw [hD2]; exact hM1)
      0x60013e0e#32 rf2.X10 rf2.X11 rf2.X12 (0#32 - rf2.X10)
      (rf2.X10 + ((0#32 - rf2.X10) &&& 3#32)) rf2.X15 ((0#32 - rf2.X10) &&& 3#32)
      rf2.X1 rf2.X2 (rfCalleeRegs rf2) m0 rfl
  have h2A0 : rf2.X10 = dst := by dsimp only [rf2]; rw [hR2]; exact h1A0.trans hA0
  rw [h2A0] at h3A0; rw [h2A0, bv32_neg_and3_of_mod4 dst hAl] at h3A6
  rw [h2A0, bv32_neg_and3_of_mod4 dst hAl, BitVec.add_zero] at h3A4
  obtain ⟨st4, hS4, hL4, hPc4, hR4, hD4⟩ :=
    boot0Step_bgeu env hPc3 boot0_memset_bgeu_3e0e (by decide)
  have hBr4 : (st3.mach.data.regs.get .a0).ult (st3.mach.data.regs.get .a4) = false := by
    rw [h3A0, h3A4, bv32_ult_false_iff]; exact Nat.le_refl _
  simp only [hBr4, Bool.not_false, ↓reduceIte] at hPc4
  -- 3. p3 + BGEU (not taken -> 0x60013e2e)
  let rf4 := st4.mach.data.regs
  obtain ⟨st5, hB5, hL5, hPc5, hM5, h5A0, h5A1, h5A2, h5A3, h5A4, _, _, h5Ra, h5Sp, h5Cal⟩ :=
    memset_seg env tr_memset_p3 chk_memset_p3 hPc4 (by rw [hD4]; exact hM3)
      0x60013e2a#32 rf4.X10 rf4.X11 (rf4.X12 - rf4.X16)
      (((rf4.X12 - rf4.X16) &&& (-4 : Int64).toBitVec.setWidth 32) + rf4.X14)
      rf4.X14 rf4.X15 rf4.X16 rf4.X1 rf4.X2 (rfCalleeRegs rf4) m0 rfl
  have h4A2 : rf4.X12 = BitVec.ofNat 32 (4 * nWords) := by
    dsimp only [rf4]; rw [hR4]
    exact h3A2.trans (by dsimp only [rf2]; rw [hR2]; exact h1A2.trans hA2)
  have h4A6 : rf4.X16 = 0#32 := by dsimp only [rf4]; rw [hR4]; exact h3A6
  have h4A4 : rf4.X14 = dst := by dsimp only [rf4]; rw [hR4]; exact h3A4
  rw [h4A2, h4A6, BitVec.sub_zero] at h5A2; rw [h4A4] at h5A4
  rw [h4A2, h4A6, h4A4, BitVec.sub_zero,
      bv32_and_neg4_of_mod4 _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega), BitVec.add_comm] at h5A3
  obtain ⟨st6, hS6, hL6, hPc6, hR6, hD6⟩ :=
    boot0Step_bgeu env hPc5 boot0_memset_bgeu_3e2a (by decide)
  have hBr6 : (st5.mach.data.regs.get .a4).ult (st5.mach.data.regs.get .a3) = true := by
    rw [h5A4, h5A3, bv32_ult_iff,
        bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega),
        bv32_ofNat_toNat_lt _ hN4Lt]; omega
  simp only [hBr6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc6
  -- 4. p4 -> word-fill loop
  let rf6 := st6.mach.data.regs
  obtain ⟨st7, hB7, hL7, hPc7, hM7, h7A0, _, h7A2, h7A3, h7A4, h7A5, _, h7Ra, h7Sp, h7Cal⟩ :=
    memset_seg env tr_memset_p4 chk_memset_p4 hPc6 (by rw [hD6]; exact hM5)
      0x60013e3e#32 rf6.X10 rf6.X11 rf6.X12 rf6.X13 rf6.X14
      ((rf6.X11 &&& 255#32) * 0x01010101#32) (rf6.X11 &&& 255#32)
      rf6.X1 rf6.X2 (rfCalleeRegs rf6) m0 rfl
  have h6A1 : rf6.X11 = c := by
    have h31 : st3.mach.data.regs.get .a1 = c :=
      h3A1.trans (by dsimp only [rf2]; rw [hR2]; exact h1A1.trans hA1)
    dsimp only [rf6]; rw [hR6]; exact h5A1.trans (by dsimp only [rf4]; rw [hR4]; exact h31)
  rw [h6A1] at h7A5
  let Inv : Nat → MmioState 32 → Prop := fun i s =>
    i ≤ nWords ∧ s.mach.pc = pc64 (if i < nWords then 0x60013e3e#32 else 0x60013e46#32) ∧
    s.mach.data.regs.get .a0 = dst ∧ s.mach.data.regs.get .ra = ra ∧
    s.mach.data.regs.get .sp = sp0 ∧ rfCalleeRegs s.mach.data.regs = rfCalleeRegs rf0 ∧
    s.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) ∧
    s.mach.data.regs.get .a5 = fillWord ∧ s.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nWords) ∧
    ∃ w : Nat → BitVec 32, (∀ j < i, w j = fillWord) ∧
      (s.mach.data.dmem =⋆ (CryptoRegionV2.word dst nWords w).asSep ⋆ frame)
  have hLoopStep : ∀ i s, Inv i s → i < nWords →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hPcs, hA0s, hRas, hSps, hCals, hA4s, hA3s, hA5s, hA2s, w, hw, hMems⟩ hi
    simp only [hi, ↓reduceIte] at hPcs
    let off := BitVec.ofNat 32 (4 * i)
    let ms : CryptoMemV2 := ⟨.word dst nWords w, .empty, .empty, .empty, .empty, .empty⟩
    let rs := mkCryptoRegsV2 s.mach.data.regs [(.a4, .ptr 0 dst off), (.a5, .val fillWord)]
    have hAgs : rs.agrees ms s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨Reg.noConfusion, hA4s, rfl⟩
      · exact ⟨Reg.noConfusion, hA5s, trivial⟩
    have hOffNat : off.toNat = 4 * i := bv32_ofNat_toNat_lt _ (by omega)
    let w' := fun j => if j == off.toNat / 4 then fillWord else w j
    let ms' : CryptoMemV2 := ⟨.word dst nWords w', .empty, .empty, .empty, .empty, .empty⟩
    have hRunL : cryptoSymTraceV2 tr_memset_wloop ⟨0x60013e3e#32, rs, ms⟩ =
        some ⟨0x60013e42#32, rs.set .a4 (.ptr 0 dst (off + 4#32)), ms'⟩ :=
      symV2_cons rfl
        (symV2_sw0_word 2 .a5 .a4 0x60013e3e#32 dst fillWord 0 nWords w off rs ms rfl rfl rfl
          (by rw [hOffNat]; omega) (by rw [hOffNat]; omega))
        (symV2_cons rfl (symV2_addi_ptr 2 .a4 .a4 (4 : Int64) _ dst off 0 rs _ rfl) rfl)
    have hVw : (CryptoRegionV2.word dst nWords w).Valid := ⟨hAl, by omega⟩
    obtain ⟨sa, hBa, hLa, hPca, hRega, hMema⟩ := cryptoSymTraceV2_sound env tr_memset_wloop
      chk_memset_wloop ⟨hPcs, hAgs, cryptoMemV2_mk1_matches hVw hMems⟩ hRunL
    change sa.mach.pc = pc64 0x60013e42#32 at hPca
    have hStep4 : off + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) := by
      dsimp only [off]
      rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 32) (by omega)
    have hA4a : sa.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h : sa.mach.data.regs.get .a4 = dst + (off + 4#32) := (hRega .a4).1
      rw [h, hStep4]
    have hA3a : sa.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) :=
      (hRega .a3).1.trans hA3s
    obtain ⟨sb, hSb, hLb, hPcb, hRb, hDb⟩ :=
      boot0Step_bltu env hPca boot0_memset_bltu_3e42 (by decide)
    have hBrb : (sa.mach.data.regs.get .a4).ult (sa.mach.data.regs.get .a3) =
        decide (i + 1 < nWords) := by
      rw [hA4a, hA3a, BitVec.ult,
          bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ (by omega)]; omega),
          bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega),
          bv32_ofNat_toNat_lt _ (by omega), bv32_ofNat_toNat_lt _ hN4Lt]
      by_cases hlt : i + 1 < nWords <;>
        simp [hlt,
          show (dst.toNat + 4 * (i + 1) < dst.toNat + 4 * nWords) ↔ i + 1 < nWords by omega]
    rw [hBrb] at hPcb
    have hPcb' : sb.mach.pc = pc64 (if i + 1 < nWords then 0x60013e3e#32 else 0x60013e46#32) := by
      by_cases hlt : i + 1 < nWords <;> simp [hlt] at hPcb ⊢ <;> exact hPcb
    refine ⟨3, sb, hBa.trans (boot0Steps_one hSb), hLb.trans hLa, by omega, hPcb',
      by rw [hRb]; exact (hRega .a0).1.trans hA0s, by rw [hRb]; exact (hRega .ra).1.trans hRas,
      by rw [hRb]; exact (hRega .sp).1.trans hSps,
      by rw [hRb]; exact (calleeRegs_rf_eq hRega rfl).trans hCals,
      by rw [hRb]; exact hA4a, by rw [hRb]; exact hA3a, by rw [hRb]; exact (hRega .a5).1,
      by rw [hRb]; exact (hRega .a2).1.trans hA2s, w', ?_,
      by rw [hDb]; exact (cryptoMemV2_mk1_unmatch hMema).2⟩
    intro j hj; dsimp only [w']; rw [hOffNat, show 4 * i / 4 = i by omega]
    by_cases hji : j = i
    · subst hji; simp
    · rw [beq_false_of_ne hji]; exact hw j (by omega)
  have hInv0 : Inv 0 st7 := by
    refine ⟨by omega, by simp only [show 0 < nWords by omega, ↓reduceIte]; exact hPc7,
      h7A0.trans (by dsimp only [rf6]; rw [hR6]
                     exact h5A0.trans (by dsimp only [rf4]; rw [hR4]; exact h3A0)),
      h7Ra.trans (by dsimp only [rf6]; rw [hR6]; exact h5Ra.trans (by
        dsimp only [rf4]; rw [hR4]; exact h3Ra.trans (by
          dsimp only [rf2]; rw [hR2]; exact h1Ra.trans hRa))),
      h7Sp.trans (by dsimp only [rf6]; rw [hR6]; exact h5Sp.trans (by
        dsimp only [rf4]; rw [hR4]; exact h3Sp.trans (by
          dsimp only [rf2]; rw [hR2]; exact h1Sp))),
      h7Cal.trans (by dsimp only [rf6]; rw [hR6]; exact h5Cal.trans (by
        dsimp only [rf4]; rw [hR4]; exact h3Cal.trans (by
          dsimp only [rf2]; rw [hR2]; exact h1Cal))),
      by rw [show 4 * 0 = 0 from rfl, BitVec.add_zero]
         exact h7A4.trans (by dsimp only [rf6]; rw [hR6]; exact h5A4),
      h7A3.trans (by dsimp only [rf6]; rw [hR6]; exact h5A3), h7A5,
      h7A2.trans (by dsimp only [rf6]; rw [hR6]; exact h5A2),
      initW, fun j hj => absurd hj (by omega), (cryptoMemV2_mk1_unmatch hM7).2⟩
  obtain ⟨_, st8, hBL, hLL, _, hPc8, h8A0, h8Ra, h8Sp, h8Cal, _, h8A3, _, h8A2, wFinal, hwF, hM8⟩ :=
    boot0Steps_loop_bdd nWords Inv hLoopStep nWords 0 st7 (by omega) hInv0
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hPc8; simp only [Nat.zero_add] at hwF
  -- 6. epil + BGEU (taken) + ret
  let m8 : CryptoMemV2 := ⟨.word dst nWords wFinal, .empty, .empty, .empty, .empty, .empty⟩
  let rf8 := st8.mach.data.regs
  have hVf : (CryptoRegionV2.word dst nWords wFinal).Valid := ⟨hAl, by omega⟩
  obtain ⟨st9, hB9, hL9, hPc9, hM9, h9A0, _, _, h9A3, h9A4, _, _, h9Ra, h9Sp, h9Cal⟩ :=
    memset_seg env tr_memset_epil chk_memset_epil hPc8 (cryptoMemV2_mk1_matches hVf hM8)
      0x60013e4c#32 rf8.X10 rf8.X11 (rf8.X12 &&& 3#32) rf8.X13
      (rf8.X13 + (rf8.X12 &&& 3#32)) rf8.X15 rf8.X16 rf8.X1 rf8.X2 (rfCalleeRegs rf8) m8 rfl
  rw [show rf8.X13 = dst + BitVec.ofNat 32 (4 * nWords) from h8A3] at h9A3 h9A4
  rw [show rf8.X12 = BitVec.ofNat 32 (4 * nWords) from h8A2,
      bv32_and3_of_mod4 _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega), BitVec.add_zero] at h9A4
  obtain ⟨st10, hS10, hL10, hPc10, hR10, hD10⟩ :=
    boot0Step_bgeu env hPc9 boot0_memset_bgeu_3e4c (by decide)
  have hBr10 : (st9.mach.data.regs.get .a3).ult (st9.mach.data.regs.get .a4) = false := by
    rw [h9A3, h9A4, bv32_ult_false_iff]; exact Nat.le_refl _
  simp only [hBr10, Bool.not_false, ↓reduceIte] at hPc10
  obtain ⟨st11, hRet, hL11, hPc11, hR11, hD11⟩ :=
    boot0Step_ret env hPc10 (by rw [hR10]; exact h9Ra.trans h8Ra) hRaAl boot0_memset_ret_3e5a
  refine ⟨_, st11,
    ((((((((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)).trans hB5).trans
      (boot0Steps_one hS6)).trans hB7).trans hBL).trans hB9).trans
      ((boot0Steps_one hS10).trans (boot0Steps_one hRet)),
    hL11.trans (hL10.trans (hL9.trans (hLL.trans (hL7.trans (hL6.trans (hL5.trans (hL4.trans
      (hL3.trans (hL2.trans hL1))))))))),
    hPc11, by rw [hR11, hR10]; exact h9A0.trans h8A0, by rw [hR11, hR10]; exact h9Sp.trans h8Sp,
    fun r hr => by rw [hR11, hR10]; exact calleeRegs_to_forall (h9Cal.trans h8Cal) r hr,
    by rw [hD11, hD10, ← wordRegionV2_congr dst nWords wFinal (fun _ => fillWord) hwF]
       exact (cryptoMemV2_mk1_unmatch hM9).2⟩

private structure MemcpyRegs where
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t6 : BitVec 32

private structure MemcpyCkpt where
  pc : BitVec 32
  ra : BitVec 32
  sp : BitVec 32
  regs : MemcpyRegs
  callee : CalleeRegs
  mem : CryptoMemV2

private noncomputable def getMemcpyCkpt (cs : CryptoSymStateV2) : MemcpyCkpt :=
  { pc := cs.pc, ra := (cs.regs.get .ra).eval, sp := (cs.regs.get .sp).eval,
    regs := { a0 := (cs.regs.get .a0).eval, a1 := (cs.regs.get .a1).eval,
              a2 := (cs.regs.get .a2).eval, a3 := (cs.regs.get .a3).eval,
              a4 := (cs.regs.get .a4).eval, a6 := (cs.regs.get .a6).eval,
              a7 := (cs.regs.get .a7).eval, t6 := (cs.regs.get .t6).eval },
    callee := getCalleeRegs cs.regs, mem := cs.mem }

private theorem memcpy_seg (env : MmioEnv 32) (tr : List (BitVec 32 × Nat × Operation))
    (hChk : boot0CheckTrace tr) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {m : CryptoMemV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (hPc : st0.mach.pc = pc64 pc0) (hAg : cr0.agrees m st0.mach.data.regs)
    (hM : m.Matches frame st0.mach.data.dmem)
    (pc1 ra sp a0 a1 a2 a3 a4 a6 a7 t6 : BitVec 32) (cal : CalleeRegs) (m1 : CryptoMemV2)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m⟩).map getMemcpyCkpt =
      some ⟨pc1, ra, sp, ⟨a0, a1, a2, a3, a4, a6, a7, t6⟩, cal, m1⟩) :
    ∃ st1, Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 pc1 ∧ m1.Matches frame st1.mach.data.dmem ∧
      st1.mach.data.regs.get .ra = ra ∧ st1.mach.data.regs.get .sp = sp ∧
      st1.mach.data.regs.get .a0 = a0 ∧ st1.mach.data.regs.get .a1 = a1 ∧
      st1.mach.data.regs.get .a2 = a2 ∧ st1.mach.data.regs.get .a3 = a3 ∧
      st1.mach.data.regs.get .a4 = a4 ∧ st1.mach.data.regs.get .a6 = a6 ∧
      st1.mach.data.regs.get .a7 = a7 ∧ st1.mach.data.regs.get .t6 = t6 ∧
      rfCalleeRegs st1.mach.data.regs = cal := by
  obtain ⟨_, st1, hB, hL, ⟨hP, hR, hMe⟩, hEq⟩ :=
    symV2_ckpt env tr hChk getMemcpyCkpt
      ⟨pc1, ra, sp, ⟨a0, a1, a2, a3, a4, a6, a7, t6⟩, cal, m1⟩ ⟨hPc, hAg, hM⟩ hRun
  exact ⟨st1, hB, hL, hP.trans (congrArg pc64 (congrArg MemcpyCkpt.pc hEq)),
    mem_matches_cast (congrArg MemcpyCkpt.mem hEq) hMe,
    (hR .ra).1.trans (congrArg MemcpyCkpt.ra hEq), (hR .sp).1.trans (congrArg MemcpyCkpt.sp hEq),
    (hR .a0).1.trans (congrArg (fun c => c.regs.a0) hEq),
    (hR .a1).1.trans (congrArg (fun c => c.regs.a1) hEq),
    (hR .a2).1.trans (congrArg (fun c => c.regs.a2) hEq),
    (hR .a3).1.trans (congrArg (fun c => c.regs.a3) hEq),
    (hR .a4).1.trans (congrArg (fun c => c.regs.a4) hEq),
    (hR .a6).1.trans (congrArg (fun c => c.regs.a6) hEq),
    (hR .a7).1.trans (congrArg (fun c => c.regs.a7) hEq),
    (hR .t6).1.trans (congrArg (fun c => c.regs.t6) hEq),
    calleeRegs_rf_eq hR (congrArg MemcpyCkpt.callee hEq)⟩

/-- **Machine-Code Proof of `memcpy` (`0x6001_3df4`, Aligned Word-Copy Fast Path) on
`bao1x-boot0.img`:**
For any 4-byte-aligned disjoint buffers `dst`, `src` of `nWords ≥ 4` words (`4 * nWords` bytes)
and 16-byte stack `[spBase, spBase + 16)` with `sp = spBase + 16`, executes `Boot0Steps` with
ZERO MMIO events, copies `srcW` to `dst` verbatim, returns `a0 = dst` to `ra`, and preserves
`sp` and ALL callee-saved registers `s0..s11`. -/
public theorem bao1xBoot0_memcpy_aligned_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase dst src ra : BitVec 32) (nWords : Nat)
    (stackW dstInit srcW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst)
    (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (4 * nWords))
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hNGe : 4 ≤ nWords)
    (hSpAl : spBase.toNat % 4 = 0) (hSpNoWrap : spBase.toNat + 16 < 2 ^ 32)
    (hDstAl : dst.toNat % 4 = 0) (hDstNoWrap : dst.toNat + 4 * nWords < 2 ^ 32)
    (hSrcAl : src.toNat % 4 = 0) (hSrcNoWrap : src.toNat + 4 * nWords < 2 ^ 32)
    (hMem : (st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word dst nWords dstInit).asSep ⋆
      (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame)) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .a0 = dst ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word dst nWords srcW).asSep ⋆
        (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame) := by
  have hN4Lt : 4 * nWords < 2 ^ 32 := by omega
  have hVsp : (CryptoRegionV2.word spBase 4 stackW).Valid := ⟨hSpAl, by omega⟩
  have hVdst : (CryptoRegionV2.word dst nWords dstInit).Valid := ⟨hDstAl, by omega⟩
  have hVsrc : (CryptoRegionV2.word src nWords srcW).Valid := ⟨hSrcAl, by omega⟩
  let rf0 := st.mach.data.regs
  let m0 : CryptoMemV2 :=
    ⟨.word spBase 4 stackW, .word dst nWords dstInit, .word src nWords srcW, .empty, .empty, .empty⟩
  -- 1. p1 + p2 + BLTU (not taken)
  obtain ⟨st1, hB1, hL1, hPc1, hM1, h1Ra, h1Sp, h1A0, h1A1, h1A2, _, _, _, _, _, h1Cal⟩ :=
    memcpy_seg env tr_memcpy_p1 chk_memcpy_p1 hPc (CryptoRegsV2.ofRegFile_agrees m0 _)
      (cryptoMemV2_mk3_matches hVsp hVdst hVsrc hMem)
      0x60013e68#32 rf0.X1 rf0.X2 rf0.X10 rf0.X11 rf0.X12 rf0.X13 rf0.X14 rf0.X16 rf0.X17 rf0.X31
      (rfCalleeRegs rf0) m0 rfl
  let rf1 := st1.mach.data.regs
  let r1 := mkCryptoRegsV2 rf1 [(.sp, .ptr 0 spBase 16#32)]
  have hAg1 : r1.agrees m0 rf1 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; exact ⟨Reg.noConfusion, h1Sp.trans hSp, rfl⟩
  let stackW1 := fun j => if j == 3 then rf1.X8 else stackW j
  have hS0Slot : stackW1 3 = rf0.X8 := congrArg CalleeRegs.s0 h1Cal
  have hVsp1 : (CryptoRegionV2.word spBase 4 stackW1).Valid := ⟨hSpAl, by omega⟩
  let m1 : CryptoMemV2 :=
    ⟨.word spBase 4 stackW1, .word dst nWords dstInit, .word src nWords srcW,
     .empty, .empty, .empty⟩
  obtain ⟨st2, hB2, hL2, hPc2, hM2, h2Ra, h2Sp, h2A0, h2A1, h2A2, h2A3, _, _, _, _, h2Cal⟩ :=
    memcpy_seg env tr_memcpy_p2 chk_memcpy_p2 hPc1 hAg1 hM1
      0x60013e6e#32 rf1.X1 (spBase + 0#32) rf1.X10 rf1.X11 rf1.X12 16#32 rf1.X14 rf1.X16
      rf1.X17 rf1.X31
      (rfCalleeRegs rf1) m1 rfl
  rw [BitVec.add_zero] at h2Sp
  obtain ⟨st3, hS3, hL3, hPc3, hR3, hD3⟩ :=
    boot0Step_bltu env hPc2 boot0_memcpy_bltu_3e6e (by decide)
  have hBr3 : (st2.mach.data.regs.get .a2).ult (st2.mach.data.regs.get .a3) = false := by
    rw [h2A2, show rf1.X12 = BitVec.ofNat 32 (4 * nWords) from h1A2.trans hA2, h2A3,
        bv32_ult_false_iff, bv32_ofNat_toNat_lt _ hN4Lt]; change 16 ≤ 4 * nWords; omega
  simp only [hBr3, Bool.false_eq_true, ↓reduceIte] at hPc3
  -- 3. p3 + BGEU (taken -> 0x60013e98)
  let rf3 := st3.mach.data.regs
  obtain ⟨st4, hB4, hL4, hPc4, hM4, h4Ra, h4Sp, h4A0, h4A1, h4A2, _, _, h4A6, _, h4T6, h4Cal⟩ :=
    memcpy_seg env tr_memcpy_p3 chk_memcpy_p3 hPc3 (CryptoRegsV2.ofRegFile_agrees m1 _)
      (by rw [hD3]; exact hM2)
      0x60013e7e#32 rf3.X1 rf3.X2 rf3.X10 rf3.X11 rf3.X12 (0#32 - rf3.X10) rf3.X14
      ((0#32 - rf3.X10) &&& 3#32) rf3.X17 (rf3.X10 + ((0#32 - rf3.X10) &&& 3#32))
      (rfCalleeRegs rf3) m1 rfl
  have h3A0 : rf3.X10 = dst := by dsimp only [rf3]; rw [hR3]; exact h2A0.trans (h1A0.trans hA0)
  rw [h3A0] at h4A0; rw [h3A0, bv32_neg_and3_of_mod4 dst hDstAl] at h4A6
  rw [h3A0, bv32_neg_and3_of_mod4 dst hDstAl, BitVec.add_zero] at h4T6
  obtain ⟨st5, hS5, hL5, hPc5, hR5, hD5⟩ :=
    boot0Step_bgeu env hPc4 boot0_memcpy_bgeu_3e7e (by decide)
  have hBr5 : (st4.mach.data.regs.get .a0).ult (st4.mach.data.regs.get .t6) = false := by
    rw [h4A0, h4T6, bv32_ult_false_iff]; exact Nat.le_refl _
  simp only [hBr5, Bool.not_false, ↓reduceIte] at hPc5
  -- 4. p4 + BNEZ + BGEU + p5
  let rf5 := st5.mach.data.regs
  obtain ⟨st6, hB6, hL6, hPc6, hM6, h6Ra, h6Sp, h6A0, _, h6A2, h6A3, h6A4, _, h6A7, h6T6, h6Cal⟩ :=
    memcpy_seg env tr_memcpy_p4 chk_memcpy_p4 hPc5 (CryptoRegsV2.ofRegFile_agrees m1 _)
      (by rw [hD5]; exact hM4)
      0x60013eac#32 rf5.X1 rf5.X2 rf5.X10 rf5.X11 ((rf5.X11 + rf5.X16) &&& 3#32)
      (rf5.X31 + ((rf5.X12 - rf5.X16) &&& (-4 : Int64).toBitVec.setWidth 32))
      ((rf5.X12 - rf5.X16) &&& (-4 : Int64).toBitVec.setWidth 32)
      rf5.X16 (rf5.X12 - rf5.X16) rf5.X31
      { rfCalleeRegs rf5 with s0 := rf5.X11 + rf5.X16 } m1 rfl
  have h5A1 : rf5.X11 = src := by
    dsimp only [rf5]; rw [hR5]
    exact h4A1.trans (by dsimp only [rf3]; rw [hR3]; exact h2A1.trans (h1A1.trans hA1))
  have h5A2 : rf5.X12 = BitVec.ofNat 32 (4 * nWords) := by
    dsimp only [rf5]; rw [hR5]
    exact h4A2.trans (by dsimp only [rf3]; rw [hR3]; exact h2A2.trans (h1A2.trans hA2))
  have h5A6 : rf5.X16 = 0#32 := by dsimp only [rf5]; rw [hR5]; exact h4A6
  have h5T6 : rf5.X31 = dst := by dsimp only [rf5]; rw [hR5]; exact h4T6
  have h5Cal : rfCalleeRegs rf5 = rfCalleeRegs rf0 := by
    dsimp only [rf5]; rw [hR5]
    exact h4Cal.trans (by dsimp only [rf3]; rw [hR3]; exact h2Cal.trans h1Cal)
  rw [h5A1, h5A6, BitVec.add_zero, bv32_and3_of_mod4 src hSrcAl] at h6A2
  rw [h5T6] at h6T6; rw [h5A2, h5A6, BitVec.sub_zero] at h6A7
  rw [h5A2, h5A6, BitVec.sub_zero,
      bv32_and_neg4_of_mod4 _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega)] at h6A4
  rw [h5T6, h5A2, h5A6, BitVec.sub_zero,
      bv32_and_neg4_of_mod4 _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega)] at h6A3
  rw [h5Cal, h5A1, h5A6, BitVec.add_zero] at h6Cal
  obtain ⟨st7, hS7, hL7, hPc7, hR7, hD7⟩ :=
    boot0Step_bne env hPc6 boot0_memcpy_bnez_3eac (by decide)
  have hBr7 : (st6.mach.data.regs.get .a2 != st6.mach.data.regs.get .x0) = false := by
    rw [h6A2]; rfl
  simp only [hBr7, Bool.false_eq_true, ↓reduceIte] at hPc7
  obtain ⟨st8, hS8, hL8, hPc8, hR8, hD8⟩ :=
    boot0Step_bgeu env hPc7 boot0_memcpy_bgeu_3eae (by decide)
  have hBr8 : (st7.mach.data.regs.get .t6).ult (st7.mach.data.regs.get .a3) = true := by
    rw [hR7, h6T6, h6A3, bv32_ult_iff,
        bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega),
        bv32_ofNat_toNat_lt _ hN4Lt]; omega
  simp only [hBr8, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc8
  let rf8 := st8.mach.data.regs
  obtain ⟨st9, hB9, hL9, hPc9, hM9, h9Ra, h9Sp, h9A0, _, h9A2, h9A3, h9A4, _, h9A7, h9T6, h9Cal⟩ :=
    memcpy_seg env tr_memcpy_p5 chk_memcpy_p5 hPc8 (CryptoRegsV2.ofRegFile_agrees m1 _)
      (by rw [hD8, hD7]; exact hM6)
      0x60013eb4#32 rf8.X1 rf8.X2 rf8.X10 rf8.X11 (0#32 + rf8.X8) rf8.X13 rf8.X14 rf8.X16
      rf8.X17 rf8.X31 (rfCalleeRegs rf8) m1 rfl
  -- 5. Word-copy loop (`nWords` iterations)
  let calLoop : CalleeRegs := { rfCalleeRegs rf0 with s0 := src }
  let Inv : Nat → MmioState 32 → Prop := fun i s =>
    i ≤ nWords ∧ s.mach.pc = pc64 (if i < nWords then 0x60013eb4#32 else 0x60013ec2#32) ∧
    s.mach.data.regs.get .a0 = dst ∧ s.mach.data.regs.get .ra = ra ∧
    s.mach.data.regs.get .sp = spBase ∧ rfCalleeRegs s.mach.data.regs = calLoop ∧
    s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) ∧
    s.mach.data.regs.get .a4 = BitVec.ofNat 32 (4 * nWords) ∧
    s.mach.data.regs.get .a7 = BitVec.ofNat 32 (4 * nWords) ∧
    ∃ w : Nat → BitVec 32, (∀ j < i, w j = srcW j) ∧
      (s.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW1).asSep ⋆
        (CryptoRegionV2.word dst nWords w).asSep ⋆
        (CryptoRegionV2.word src nWords srcW).asSep ⋆ frame)
  have hLoopStep : ∀ i s, Inv i s → i < nWords →
      ∃ k s', Boot0Steps env k s s' ∧ s'.mmioLog = s.mmioLog ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hPcs, hA0s, hRas, hSps, hCals, hT6s, hA2s, hA3s, hA4s, hA7s, w, hw, hMems⟩ hi
    simp only [hi, ↓reduceIte] at hPcs
    let off := BitVec.ofNat 32 (4 * i)
    let ms : CryptoMemV2 :=
      ⟨.word spBase 4 stackW1, .word dst nWords w, .word src nWords srcW, .empty, .empty, .empty⟩
    let rs := mkCryptoRegsV2 s.mach.data.regs [(.t6, .ptr 1 dst off), (.a2, .ptr 2 src off)]
    have hAgs : rs.agrees ms s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨Reg.noConfusion, hT6s, rfl⟩
      · exact ⟨Reg.noConfusion, hA2s, rfl⟩
    have hOffNat : off.toNat = 4 * i := bv32_ofNat_toNat_lt _ (by omega)
    let v := srcW (off.toNat / 4)
    let w' := fun j => if j == off.toNat / 4 then v else w j
    let ms' : CryptoMemV2 :=
      ⟨.word spBase 4 stackW1, .word dst nWords w', .word src nWords srcW, .empty, .empty, .empty⟩
    let rs1 := rs.set .a5 (.val v); let rs2 := rs1.set .t6 (.ptr 1 dst (off + 4#32))
    let rs3 := rs2.set .a2 (.ptr 2 src (off + 4#32))
    have hRunL : cryptoSymTraceV2 tr_memcpy_wloop ⟨0x60013eb4#32, rs, ms⟩ =
        some ⟨0x60013ebe#32, rs3, ms'⟩ :=
      symV2_cons rfl
        (symV2_lw0_word 2 .a5 .a2 0x60013eb4#32 src 2 nWords srcW off rs ms rfl rfl
          (by rw [hOffNat]; omega) (by rw [hOffNat]; omega))
        (symV2_cons rfl
          (symV2_sw0_word 4 .a5 .t6 _ dst v 1 nWords w off rs1 ms rfl rfl rfl
            (by rw [hOffNat]; omega) (by rw [hOffNat]; omega))
          (symV2_cons rfl (symV2_addi_ptr 2 .t6 .t6 (4 : Int64) _ dst off 1 rs1 _ rfl)
            (symV2_cons rfl (symV2_addi_ptr 2 .a2 .a2 (4 : Int64) _ src off 2 rs2 _ rfl) rfl)))
    have hVw : (CryptoRegionV2.word dst nWords w).Valid := ⟨hDstAl, by omega⟩
    obtain ⟨sa, hBa, hLa, hPca, hRega, hMema⟩ := cryptoSymTraceV2_sound env tr_memcpy_wloop
      chk_memcpy_wloop ⟨hPcs, hAgs, cryptoMemV2_mk3_matches hVsp1 hVw hVsrc hMems⟩ hRunL
    change sa.mach.pc = pc64 0x60013ebe#32 at hPca
    have hStep4 : off + 4#32 = BitVec.ofNat 32 (4 * (i + 1)) := by
      dsimp only [off]
      rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 32) (by omega)
    have hT6a : sa.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h : sa.mach.data.regs.get .t6 = dst + (off + 4#32) := (hRega .t6).1
      rw [h, hStep4]
    have hA2a : sa.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (i + 1)) := by
      have h : sa.mach.data.regs.get .a2 = src + (off + 4#32) := (hRega .a2).1
      rw [h, hStep4]
    have hA3a : sa.mach.data.regs.get .a3 = dst + BitVec.ofNat 32 (4 * nWords) :=
      (hRega .a3).1.trans hA3s
    obtain ⟨sb, hSb, hLb, hPcb, hRb, hDb⟩ :=
      boot0Step_bltu env hPca boot0_memcpy_bltu_3ebe (by decide)
    have hBrb : (sa.mach.data.regs.get .t6).ult (sa.mach.data.regs.get .a3) =
        decide (i + 1 < nWords) := by
      rw [hT6a, hA3a, BitVec.ult,
          bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ (by omega)]; omega),
          bv32_add_toNat_noWrap _ _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega),
          bv32_ofNat_toNat_lt _ (by omega), bv32_ofNat_toNat_lt _ hN4Lt]
      by_cases hlt : i + 1 < nWords <;>
        simp [hlt,
          show (dst.toNat + 4 * (i + 1) < dst.toNat + 4 * nWords) ↔ i + 1 < nWords by omega]
    rw [hBrb] at hPcb
    have hPcb' : sb.mach.pc = pc64 (if i + 1 < nWords then 0x60013eb4#32 else 0x60013ec2#32) := by
      by_cases hlt : i + 1 < nWords <;> simp [hlt] at hPcb ⊢ <;> exact hPcb
    refine ⟨5, sb, hBa.trans (boot0Steps_one hSb), hLb.trans hLa, by omega, hPcb',
      by rw [hRb]; exact (hRega .a0).1.trans hA0s, by rw [hRb]; exact (hRega .ra).1.trans hRas,
      by rw [hRb]; exact (hRega .sp).1.trans hSps,
      by rw [hRb]; exact (calleeRegs_rf_eq hRega rfl).trans hCals,
      by rw [hRb]; exact hT6a, by rw [hRb]; exact hA2a, by rw [hRb]; exact hA3a,
      by rw [hRb]; exact (hRega .a4).1.trans hA4s, by rw [hRb]; exact (hRega .a7).1.trans hA7s,
      w', ?_, by rw [hDb]; exact (cryptoMemV2_mk3_unmatch hMema).2.2.2⟩
    intro j hj; dsimp only [w', v]; rw [hOffNat, show 4 * i / 4 = i by omega]
    by_cases hji : j = i
    · subst hji; simp
    · rw [beq_false_of_ne hji]; exact hw j (by omega)
  have hInv0 : Inv 0 st9 := by
    refine ⟨by omega, by simp only [show 0 < nWords by omega, ↓reduceIte]; exact hPc9,
      h9A0.trans (by dsimp only [rf8]; rw [hR8, hR7]
                     exact h6A0.trans (by dsimp only [rf5]; rw [hR5]; exact h4A0)),
      h9Ra.trans (by dsimp only [rf8]; rw [hR8, hR7]; exact h6Ra.trans (by
        dsimp only [rf5]; rw [hR5]; exact h4Ra.trans (by
          dsimp only [rf3]; rw [hR3]; exact h2Ra.trans (h1Ra.trans hRa)))),
      h9Sp.trans (by dsimp only [rf8]; rw [hR8, hR7]; exact h6Sp.trans (by
        dsimp only [rf5]; rw [hR5]; exact h4Sp.trans (by
          dsimp only [rf3]; rw [hR3]; exact h2Sp))),
      h9Cal.trans (by dsimp only [rf8]; rw [hR8, hR7]; exact h6Cal),
      by rw [show 4 * 0 = 0 from rfl, BitVec.add_zero]
         exact h9T6.trans (by dsimp only [rf8]; rw [hR8, hR7]; exact h6T6),
      by rw [show 4 * 0 = 0 from rfl, BitVec.add_zero, h9A2, BitVec.zero_add]
         have h8c : rfCalleeRegs rf8 = calLoop := by dsimp only [rf8]; rw [hR8, hR7]; exact h6Cal
         exact congrArg CalleeRegs.s0 h8c,
      h9A3.trans (by dsimp only [rf8]; rw [hR8, hR7]; exact h6A3),
      h9A4.trans (by dsimp only [rf8]; rw [hR8, hR7]; exact h6A4),
      h9A7.trans (by dsimp only [rf8]; rw [hR8, hR7]; exact h6A7),
      dstInit, fun j hj => absurd hj (by omega), (cryptoMemV2_mk3_unmatch hM9).2.2.2⟩
  obtain ⟨_, st10, hBL, hLL, _, hPc10, h10A0, h10Ra, h10Sp, h10Cal, _, _, h10A3, _, h10A7,
          wFinal, hwF, hM10⟩ :=
    boot0Steps_loop_bdd nWords Inv hLoopStep nWords 0 st9 (by omega) hInv0
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hPc10; simp only [Nat.zero_add] at hwF
  -- 6. epil1 + BLTU (not taken) + epil2 + epil3 + ret
  let m10 : CryptoMemV2 :=
    ⟨.word spBase 4 stackW1, .word dst nWords wFinal, .word src nWords srcW, .empty, .empty, .empty⟩
  let rf10 := st10.mach.data.regs
  have hVf : (CryptoRegionV2.word dst nWords wFinal).Valid := ⟨hDstAl, by omega⟩
  obtain ⟨st11, hB11, hL11, hPc11, hM11, h11Ra, h11Sp, h11A0, _, _, h11A3, h11A4, _, _, _,
          h11Cal⟩ :=
    memcpy_seg env tr_memcpy_epil1 chk_memcpy_epil1 hPc10 (CryptoRegsV2.ofRegFile_agrees m10 _)
      (cryptoMemV2_mk3_matches hVsp1 hVf hVsrc hM10)
      0x60013ece#32 rf10.X1 rf10.X2 rf10.X10 (rf10.X8 + rf10.X14) (rf10.X17 &&& 3#32)
      rf10.X13 (rf10.X13 + (rf10.X17 &&& 3#32)) rf10.X16 rf10.X17 rf10.X31
      (rfCalleeRegs rf10) m10 rfl
  rw [show rf10.X13 = dst + BitVec.ofNat 32 (4 * nWords) from h10A3] at h11A3 h11A4
  rw [show rf10.X17 = BitVec.ofNat 32 (4 * nWords) from h10A7,
      bv32_and3_of_mod4 _ (by rw [bv32_ofNat_toNat_lt _ hN4Lt]; omega), BitVec.add_zero] at h11A4
  obtain ⟨st12, hS12, hL12, hPc12, hR12, hD12⟩ :=
    boot0Step_bltu env hPc11 boot0_memcpy_bltu_3ece (by decide)
  have hBr12 : (st11.mach.data.regs.get .a3).ult (st11.mach.data.regs.get .a4) = false := by
    rw [h11A3, h11A4, bv32_ult_false_iff]; exact Nat.le_refl _
  simp only [hBr12, Bool.false_eq_true, ↓reduceIte] at hPc12
  let rf12 := st12.mach.data.regs
  obtain ⟨st13, hB13, hL13, hPc13, hM13, h13Ra, h13Sp, h13A0, _, _, _, _, _, _, _, h13Cal⟩ :=
    memcpy_seg env tr_memcpy_epil2 chk_memcpy_epil2 hPc12 (CryptoRegsV2.ofRegFile_agrees m10 _)
      (by rw [hD12]; exact hM11)
      0x60013eee#32 rf12.X1 rf12.X2 rf12.X10 rf12.X11 rf12.X12 rf12.X13 rf12.X14 rf12.X16
      rf12.X17 rf12.X31 (rfCalleeRegs rf12) m10 rfl
  let rf13 := st13.mach.data.regs
  have h13Sp' : rf13.get .sp = spBase :=
    h13Sp.trans (by dsimp only [rf12]; rw [hR12]; exact h11Sp.trans h10Sp)
  let r13 := mkCryptoRegsV2 rf13 [(.sp, .ptr 0 spBase 0#32)]
  have hAg13 : r13.agrees m10 rf13 := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; exact ⟨Reg.noConfusion, h13Sp'.trans (BitVec.add_zero spBase).symm, rfl⟩
  obtain ⟨st14, hB14, hL14, hPc14, hM14, h14Ra, h14Sp, h14A0, _, _, _, _, _, _, _, h14Cal⟩ :=
    memcpy_seg env tr_memcpy_epil3 chk_memcpy_epil3 hPc13 hAg13 hM13
      0x60013ef2#32 rf13.X1 (spBase + 16#32) rf13.X10 rf13.X11 rf13.X12 rf13.X13 rf13.X14
      rf13.X16 rf13.X17 rf13.X31 { rfCalleeRegs rf13 with s0 := stackW1 3 } m10 rfl
  have h14Ra' : st14.mach.data.regs.get .ra = ra :=
    h14Ra.trans (h13Ra.trans (by dsimp only [rf12]; rw [hR12]; exact h11Ra.trans h10Ra))
  obtain ⟨st15, hRet, hL15, hPc15, hR15, hD15⟩ :=
    boot0Step_ret env hPc14 h14Ra' hRaAl boot0_memcpy_ret_3ef2
  have h13Cal' : rfCalleeRegs rf13 = calLoop :=
    h13Cal.trans (by dsimp only [rf12]; rw [hR12]; exact h11Cal.trans h10Cal)
  rw [h13Cal', hS0Slot] at h14Cal
  refine ⟨_, st15, stackW1,
    ((((((((((((hB1.trans hB2).trans (boot0Steps_one hS3)).trans hB4).trans
      (boot0Steps_one hS5)).trans hB6).trans (boot0Steps_one hS7)).trans
      (boot0Steps_one hS8)).trans hB9).trans hBL).trans hB11).trans
      (boot0Steps_one hS12)).trans hB13).trans (hB14.trans (boot0Steps_one hRet)),
    hL15.trans (hL14.trans (hL13.trans (hL12.trans (hL11.trans (hLL.trans (hL9.trans (hL8.trans
      (hL7.trans (hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1))))))))))))),
    hPc15,
    by rw [hR15]; exact h14A0.trans (h13A0.trans (by
      dsimp only [rf12]; rw [hR12]; exact h11A0.trans h10A0)),
    by rw [hR15]; exact h14Sp,
    fun r hr => by rw [hR15]; exact calleeRegs_to_forall h14Cal r hr,
    by rw [hD15]; have hm := (cryptoMemV2_mk3_unmatch hM14).2.2.2
       rw [wordRegionV2_congr dst nWords wFinal srcW hwF] at hm; exact hm⟩


/-- Concrete `FeSqInternalContract` instantiated directly from `Boot0Ed25519SqProof`
(`bao1xBoot0_fe2625_square_internal_tight`, 579 `Boot0Steps`, zero assumptions). -/
public def fe2625SqInternalContract_concrete (env : MmioEnv 32) : FeSqInternalContract env where
  stackWords := 68
  hStackGe := by decide
  sound := fun st frame spBase pOut64 pIn stackW outInit inW ra hPc hSp hA0 hA1 hRa hRaAl
      hV0 hV1 hV2 hTight hMem => by
    obtain ⟨st', stackW', outW, hB, hLog, hPc', hSp', hCal, hMem', hLo, hHi, hBnd60, hMod⟩ :=
      bao1xBoot0_fe2625_square_internal_tight env st frame spBase pOut64 pIn stackW outInit inW ra
        hPc hSp hA0 hA1 hRa hRaAl hV0 hV1 hV2 hTight hMem
    exact ⟨579, st', stackW', outW, dalekSqInternalSpec (fun i => inW i.val),
      hB, hLog, hPc', hSp', hCal, hMem', hLo, hHi, hBnd60, hMod⟩

@[expose] public def wordRegMeta : CryptoRegionV2 → Option (BitVec 32 × Nat)
  | .word b n _ => some (b, n)
  | _ => none

@[expose] public def byteRegMeta : CryptoRegionV2 → Option (BitVec 32 × Nat)
  | .byte b n _ => some (b, n)
  | _ => none

@[expose] public def isEmptyReg : CryptoRegionV2 → Bool
  | .empty => true
  | _ => false

@[expose] public def wordAtIdx (idx : Nat) : CryptoRegionV2 → BitVec 32
  | .word _ _ w => w idx
  | _ => 0#32

@[expose] public def byteAtIdx (i : Nat) : CryptoRegionV2 → UInt8
  | .byte _ _ f => f i
  | _ => 0

public theorem exists_word_of_meta {r : CryptoRegionV2} {b : BitVec 32} {n : Nat}
    (h : wordRegMeta r = some (b, n)) : ∃ w, r = .word b n w := by
  cases r with
  | word b' n' w =>
    simp only [wordRegMeta, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨w, by rw [h.1, h.2]⟩
  | _ => simp [wordRegMeta] at h

public theorem exists_byte_of_meta {r : CryptoRegionV2} {b : BitVec 32} {n : Nat}
    (h : byteRegMeta r = some (b, n)) : ∃ f, r = .byte b n f := by
  cases r with
  | byte b' n' f =>
    simp only [byteRegMeta, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨f, by rw [h.1, h.2]⟩
  | _ => simp [byteRegMeta] at h

public theorem eq_empty_of_isEmptyReg {r : CryptoRegionV2} (h : isEmptyReg r = true) :
    r = .empty := by cases r <;> simp [isEmptyReg] at h; rfl

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
