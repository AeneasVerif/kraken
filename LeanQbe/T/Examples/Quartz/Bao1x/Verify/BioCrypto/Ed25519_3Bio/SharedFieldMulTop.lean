/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulSpec
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMul
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulCerts
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Shared `fe_mul` / `fe_sqr` / `fe_mul_a_fifo` Top-Level Executors
  (`Ed25519_3Bio.SharedFieldMulTop`)

Completes the parametric zero-Kraken-TCB `CoreIoExec` proofs of `fe_mul`, `fe_sqr`, and
`fe_mul_a_fifo` across ALL THREE active cores `c ∈ {0, 1, 2}` of `ed25519_3core`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_append readWords_getElem imemAgreeOutside
   imemAgreeOutside_writeWord readWords_eq_of_agreeOutside bv32_even_and_not1)

/-! ## 1. Reduction Phase (`mulRed_exec`) -/

private theorem bv32_add_const_toNat' {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv32_sub_const_toNat {a : BitVec 32} {k : Nat} (h : k ≤ a.toNat)
    (hk : k < 2 ^ 32) :
    (a + (-Int64.ofNat k).toBitVec.setWidth 32).toNat = a.toNat - k := by
  have hneg : ((-Int64.ofNat k).toBitVec.setWidth 32).toNat = (2 ^ 32 - k) % 2 ^ 32 := by
    have hk64 : (Int64.ofNat k).toBitVec.toNat = k := by
      change (BitVec.ofNat 64 k).toNat = k
      simp
      omega
    simp only [BitVec.toNat_setWidth, Int64.toBitVec_neg, BitVec.toNat_neg, hk64]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · decide
    · have h1 : (2 ^ 64 - k) % 2 ^ 64 = 2 ^ 64 - k := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : 2 ^ 64 - k = (2 ^ 32 - 1) * 2 ^ 32 + (2 ^ 32 - k) := by omega
      rw [h2, Nat.mul_add_mod_self_right]
  rw [BitVec.toNat_add, hneg]
  have ha := a.isLt
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [Nat.mod_eq_of_lt ha]
  · have hmod : (2 ^ 32 - k) % 2 ^ 32 = 2 ^ 32 - k := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : a.toNat + (2 ^ 32 - k) = 2 ^ 32 + (a.toNat - k) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_add_neg_cancel (a : BitVec 32) (k : Nat) (h : k ≤ a.toNat) (hk : k < 2 ^ 32) :
    (a + (-Int64.ofNat k).toBitVec.setWidth 32) + BitVec.ofNat 32 k = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv32_sub_const_toNat h hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.sub_add_cancel h, Nat.mod_eq_of_lt a.isLt]

private theorem bv32_neg_add_cancel (a : BitVec 32) (k : Nat) (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k) + (-Int64.ofNat k).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [bv32_sub_const_toNat (by rw [bv32_add_const_toNat' h]; omega) (by omega),
    bv32_add_const_toNat' h]; omega

private theorem readWord_writeWord_idx_ne' (m : Imem) (p q : BitVec 32) (v : BitVec 32)
    (hp : p.toNat < 0x1000) (hq : q.toNat < 0x1000) (hne : p.toNat / 4 ≠ q.toNat / 4) :
    (m.writeWord (p.extractLsb' 2 10) v).readWord (q.extractLsb' 2 10) =
    m.readWord (q.extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h1 : (p.extractLsb' 2 10).toNat = p.toNat / 4 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have h2 : (q.extractLsb' 2 10).toNat = q.toNat / 4 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have := congrArg BitVec.toNat heq
  omega

private theorem pureRelTrace_mulRedTop (b : Nat) :
    pureRelTrace b mulRedTopRel = pureOffsTrace b mulRedTopOffs := rfl
private theorem pureRelTrace_mulRedLoA (b : Nat) :
    pureRelTrace b mulRedLoARel = pureOffsTrace b mulRedLoAOffs := rfl
private theorem pureRelTrace_mulRedLoB (b : Nat) :
    pureRelTrace b mulRedLoBRel = pureOffsTrace b mulRedLoBOffs := rfl
private theorem pureRelTrace_redReg (b o : Nat) (ofs : Int64) (r : Kraken.RISCV.Reg) :
    pureRelTrace b (redRegRel o ofs r) = pureOffsTrace b (redRegOffs o) := rfl
private theorem pureRelTrace_mulRedEpi (b : Nat) :
    pureRelTrace b mulRedEpiRel = pureOffsTrace b mulRedEpiOffs := rfl
private theorem pureRelTrace_mulPrologue (b : Nat) :
    pureRelTrace b mulPrologueRel = pureOffsTrace b mulPrologueOffs := rfl
private theorem pureRelTrace_mulLoadMem (b : Nat) :
    pureRelTrace b mulLoadMemRel = pureOffsTrace b mulLoadMemOffs := rfl
private theorem pureRelTrace_mulPassChk (b : Nat) :
    pureRelTrace b mulPassChkRel = pureOffsTrace b mulPassChkOffs := rfl
private theorem pureRelTrace_mulPass1Save (b : Nat) :
    pureRelTrace b mulPass1SaveRel = pureOffsTrace b mulPass1SaveOffs := rfl
private theorem pureRelTrace_mulPass1Rst (b : Nat) :
    pureRelTrace b mulPass1RstRel = pureOffsTrace b mulPass1RstOffs := rfl

private theorem mulRedTop_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst retPc t7 : BitVec 32)
    (hsp : isCoreStackRange c sp 16)
    (hret : im.readWord ((sp + 48#32).extractLsb' 2 10) = retPc)
    (hdst : im.readWord ((sp + 52#32).extractLsb' 2 10) = dst)
    (ht7 : im.readWord ((sp + 28#32).extractLsb' 2 10) = t7)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x240))
    (hx2 : st.regs.X2 = sp) :
    CoreIoExec (activeCoreId c) (pureOffsTrace (mulBase c) mulRedTopOffs)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x278) ∧
        s.regs.X1 = retPc ∧ s.regs.X2 = sp ∧ s.regs.X3 = st.regs.X5 ∧
        s.regs.X4 = 2#32 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = 38#32 ∧ s.regs.X10 = dst ∧ s.regs.X11 = sp ∧
        s.regs.X12.toNat = (t7.toNat + 38 * st.gpioMask.toNat) % 2 ^ 31 ∧
        s.regs.X5.toNat = 19 * ((t7.toNat + 38 * st.gpioMask.toNat) / 2 ^ 31) ∧
        s.regs.X5.toNat ≤ 1463) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  have hLoc : ∀ k, k ≤ 56 → k % 4 = 0 →
    isLocalWordAddr (sp + (Int64.ofNat k).toBitVec.setWidth 32) := by
    intro k hk hmod
    have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    rw [h4]
    have := bv32_add_const_toNat' (a := sp) (k := k) (by omega)
    exact ⟨by omega, by omega⟩
  have hpcSum : BitVec.ofNat 32 (mulBase c + 0x240) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 +
      2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (mulBase c + 0x278) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2
  subst tr
  subst pwb
  subst hpc
  subst r2
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x240),
     ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hExec := coreIoExec_of_slBlock c (mulBase c + 0x240) 19 _ st0 im [] (dec_mulRedTop c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulRedTopRel, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨trivial, hLoc 52 (by decide) (by decide), trivial, trivial, trivial,
        hLoc 48 (by decide) (by decide), hLoc 28 (by decide) (by decide),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only at hExec
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_mulRedTop] at hExec
  refine hExec.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', _, _⟩ => ?_
  dsimp only [st0, shiftOps, List.map, mulRedTopRel, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs hm
  subst hs
  subst hm
  have htop := red_top_bv_eq t7 r26
  have h48 : (48 : Int64).toBitVec.setWidth 32 = 48#32 := rfl
  have h52 : (52 : Int64).toBitVec.setWidth 32 = 52#32 := rfl
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
  have h38 : (0#32 : BitVec 32) + (38 : Int64).toBitVec.setWidth 32 = 38#32 := by decide
  have h19 : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := by decide
  have h2 : (0#32 : BitVec 32) + (2 : Int64).toBitVec.setWidth 32 = 2#32 := by decide
  have h0add : ∀ x : BitVec 32, 0#32 + x = x := BitVec.zero_add
  have hs1 : (Int64.ofNat 1).toBitVec.toNat = 1 := rfl
  have hs31 : (Int64.ofNat 31).toBitVec.toNat = 31 := rfl
  dsimp only at htop ⊢
  rw [h48, h52, h28, hret, hdst, ht7, h38, h19, h2, h0add, h0add, hs1, hs31]
  exact ⟨rfl, hld', rfl, rfl, hpcSum, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    htop.1, htop.2.1, htop.2.2⟩

private theorem mulRedLoPair_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (src dst lo0 hi0 lo1 hi1 : BitVec 32) (isFirst : Bool)
    (hsrc : isLocalWordRange src 10) (hdst : isCoreStackRange c dst 2)
    (hdisj : rangesDisjoint src 40 dst 8)
    (hlo0 : im.readWord (src.extractLsb' 2 10) = lo0)
    (hlo1 : im.readWord ((src + 4#32).extractLsb' 2 10) = lo1)
    (hhi0 : im.readWord ((src + 32#32).extractLsb' 2 10) = hi0)
    (hhi1 : im.readWord ((src + 36#32).extractLsb' 2 10) = hi1)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x278))
    (hx4 : st.regs.X4 = if isFirst then 2#32 else 1#32)
    (hx8 : st.regs.X8 = 38#32) (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = src)
    (hcin : st.regs.X5.toNat ≤ 1463) :
    let sum0 := lo0.toNat + 38 * hi0.toNat + st.regs.X5.toNat
    let c0 := sum0 / 2 ^ 32
    let sum1 := lo1.toNat + 38 * hi1.toNat + c0
    CoreIoExec (activeCoreId c)
      (pureOffsTrace (mulBase c) mulRedLoAOffs ++ pureOffsTrace (mulBase c) mulRedLoBOffs ++
        [(BitVec.ofNat 32 (mulBase c + 0x2bc), .pure)])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = writeWords im dst [BitVec.ofNat 32 (sum0 % 2 ^ 32), BitVec.ofNat 32 (sum1 % 2 ^ 32)] ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + if isFirst then 0x278 else 0x2c0) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = (if isFirst then 1#32 else 0#32) ∧
        s.regs.X5.toNat = sum1 / 2 ^ 32 ∧ s.regs.X5.toNat ≤ 39 ∧
        s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧ s.regs.X8 = 38#32 ∧
        s.regs.X10 = dst + 8#32 ∧ s.regs.X11 = src + 8#32 ∧ s.regs.X12 = st.regs.X12) := by
  rcases hsrc with ⟨hsAl, hsLt⟩
  rcases hdst with ⟨hdLo, hdAl, hdLt⟩
  have hLocSrc : ∀ k, k ≤ 36 → k % 4 = 0 →
    isLocalWordAddr (src + (Int64.ofNat k).toBitVec.setWidth 32) := by
    intro k hk hmod
    have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    rw [h4]
    have := bv32_add_const_toNat' (a := src) (k := k) (by omega)
    exact ⟨by omega, by omega⟩
  have hStkDst : ∀ k, k ≤ 4 → k % 4 = 0 →
    isCoreStackAddr c (dst + (Int64.ofNat k).toBitVec.setWidth 32) := by
    intro k hk hmod
    have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    rw [h4]
    have := bv32_add_const_toNat' (a := dst) (k := k) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  have hpcA : BitVec.ofNat 32 (mulBase c + 0x278) + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 +
      4#32 + 4#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (mulBase c + 0x296) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpcB : BitVec.ofNat 32 (mulBase c + 0x296) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 = BitVec.ofNat 32 (mulBase c + 0x2bc) :=
        by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBrTgt :
    (BitVec.ofNat 32 (mulBase c + 0x2bc) + (-68 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x278) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hBrFall : BitVec.ofNat 32 (mulBase c + 0x2bc) + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x2c0) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx4 hx8 hx10 hx11 hcin
  subst tr
  subst pwb
  subst hpc
  subst hx4
  subst hx8
  subst r10
  subst r11
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x278),
     ⟨r1, r2, r3, if isFirst then 2#32 else 1#32, r5, r6, r7, 38#32, r9, dst, src, r12, r13, r14,
       r15⟩,
     r26, r27, false, none⟩
  have hA := coreIoExec_of_slBlock c (mulBase c + 0x278) 11 _ st0 im [] (dec_mulRedLoA c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulRedLoARel, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨hLocSrc 32 (by decide) (by decide), hLocSrc 0 (by decide) (by decide),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        hStkDst 0 (by decide) (by decide), trivial⟩)
  dsimp only at hA
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_mulRedLoA] at hA
  rw [List.append_assoc]
  refine hA.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  dsimp only [st0, shiftOps, List.map, mulRedLoARel, evalSLBlock, execMini, evalBinOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
  have h0eq : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h32eq : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
  rw [h0eq, h32eq, BitVec.add_zero, hlo0, hhi0] at hs1
  rw [h0eq, h32eq, BitVec.add_zero, BitVec.add_zero, hlo0, hhi0] at hm1
  have hr0 := red_step_bv_eq lo0 hi0 r5 hcin
  dsimp only at hr0
  rcases (⟨_, rfl⟩ : ∃ c0bv, (if (hi0 * 38#32 + r5).ult r5 then 1#32 else 0#32) +
    Kraken.RISCV.rvMulhu hi0 38#32 +
    (if (lo0 + (hi0 * 38#32 + r5)).ult (hi0 * 38#32 + r5) then 1#32 else 0#32) =
      c0bv) with ⟨c0bv, hc0bv⟩
  rcases (⟨_, rfl⟩ : ∃ o0bv, lo0 + (hi0 * 38#32 + r5) = o0bv) with ⟨o0bv, ho0bv⟩
  rw [hc0bv, ho0bv] at hr0 hs1
  rw [ho0bv] at hm1
  have hs1Pc : s1.pc = BitVec.ofNat 32 (mulBase c + 0x296) := by rw [hs1, hpcA]
  have hB := coreIoExec_of_slBlock c (mulBase c + 0x296) 14 _ s1 m1 [] (dec_mulRedLoB c)
    hld1 hnt1 hnp1 hs1Pc (by
      rw [hs1]
      dsimp only [shiftOps, List.map, mulRedLoBRel, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨hLocSrc 36 (by decide) (by decide), trivial, trivial,
        hLocSrc 4 (by decide) (by decide),
        trivial, trivial, trivial, hStkDst 4 (by decide) (by decide),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only at hB
  rw [evalSLBlock_trace_pureRel (mulBase c) _ s1 m1 rfl, pureRelTrace_mulRedLoB] at hB
  refine hB.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  dsimp only [shiftOps, List.map, mulRedLoBRel, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs2 hm2
  rw [hs1, hm1] at hs2 hm2
  dsimp only at hs2 hm2
  have h4eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have h36eq : (36 : Int64).toBitVec.setWidth 32 = 36#32 := rfl
  have hlo1' : (im.writeWord (dst.extractLsb' 2 10) o0bv).readWord ((src + 4#32).extractLsb' 2 10) =
    lo1 := by
    rw [readWord_writeWord_idx_ne' im dst (src + 4#32) o0bv (by omega)
      (by have := bv32_add_const_toNat' (a := src) (k := 4) (by omega); omega)
      (by have :=
        bv32_add_const_toNat' (a := src) (k := 4) (by omega); rcases hdisj with hd | hd <;> omega),
          hlo1]
  have hhi1' : (im.writeWord (dst.extractLsb' 2 10) o0bv).readWord
    ((src + 36#32).extractLsb' 2 10) = hi1 := by
    rw [readWord_writeWord_idx_ne' im dst (src + 36#32) o0bv (by omega)
      (by have := bv32_add_const_toNat' (a := src) (k := 36) (by omega); omega)
      (by have :=
        bv32_add_const_toNat' (a := src) (k := 36) (by omega); rcases hdisj with hd | hd <;> omega),
          hhi1]
  rw [h4eq, h36eq, hlo1', hhi1'] at hs2 hm2
  have hs2Pc : s2.pc = BitVec.ofNat 32 (mulBase c + 0x2bc) := by
    rw [hs2]
    dsimp only
    rw [hpcA, hpcB]
  have hs2x4 : s2.regs.X4 = if isFirst then 1#32 else 0#32 := by
    rw [hs2]
    dsimp only
    cases isFirst <;> decide
  have hr1 := red_step_bv_eq lo1 hi1 c0bv (by have := hr0.2.2; omega)
  have hs2r : s2.regs.X1 = r1 ∧ s2.regs.X2 = r2 ∧ s2.regs.X3 = r3 ∧
      s2.regs.X5.toNat =
        (lo1.toNat + 38 * hi1.toNat + (lo0.toNat + 38 * hi0.toNat + r5.toNat) / 2 ^ 32) / 2 ^ 32 ∧
      s2.regs.X5.toNat ≤ 39 ∧ s2.regs.X6 = r6 ∧ s2.regs.X7 = r7 ∧ s2.regs.X8 = 38#32 ∧
      s2.regs.X10 = dst + 8#32 ∧ s2.regs.X11 = src + 8#32 ∧ s2.regs.X12 = r12 := by
    rw [hs2]
    dsimp only
    exact ⟨rfl, rfl, rfl, by rw [hr1.2.1, hr0.2.1], hr1.2.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmW : m2 = writeWords im dst
      [BitVec.ofNat 32 ((lo0.toNat + 38 * hi0.toNat + r5.toNat) % 2 ^ 32),
       BitVec.ofNat 32
         ((lo1.toNat + 38 * hi1.toNat +
           (lo0.toNat + 38 * hi0.toNat + r5.toNat) / 2 ^ 32) % 2 ^ 32)] := by
    rw [hm2]
    dsimp only [writeWords]
    have ho0 : o0bv = BitVec.ofNat 32 ((lo0.toNat + 38 * hi0.toNat + r5.toNat) % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), hr0.1]
    have ho1 : lo1 + (hi1 * 38#32 + c0bv) =
        BitVec.ofNat 32
          ((lo1.toNat + 38 * hi1.toNat +
            (lo0.toNat + 38 * hi0.toNat + r5.toNat) / 2 ^ 32) % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), hr1.1, hr0.2.1]
    rw [ho0, ho1]
  have hBr := coreIoExec_branch c (mulBase c + 0x2bc) 1 .x4 .x0 (-68) 4 _ _ s2 m2
    (chk_mulBnezRed c) hBrTgt hBrFall hld2 hnt2 hnp2 hs2Pc
  refine hBr.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, _, _⟩ => ?_
  subst hs3
  subst hm3
  refine ⟨hmW, hld3, hnt2, hnp2, ?_, hs2r.1, hs2r.2.1, hs2r.2.2.1, hs2x4, hs2r.2.2.2.1,
    hs2r.2.2.2.2.1, hs2r.2.2.2.2.2.1, hs2r.2.2.2.2.2.2.1, hs2r.2.2.2.2.2.2.2.1,
    hs2r.2.2.2.2.2.2.2.2.1, hs2r.2.2.2.2.2.2.2.2.2.1, hs2r.2.2.2.2.2.2.2.2.2.2⟩
  simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hs2x4]
  cases isFirst <;> rfl

private theorem mulRedReg_exec (c : Fin 3) (o ofs : Nat) (r : Kraken.RISCV.Reg)
    (st : BioCoreState) (im : Imem) (sp dst lo : BitVec 32)
    (hreg : (r = .x3 ∧ ofs = 16) ∨ (r = .x6 ∧ ofs = 20) ∨ (r = .x7 ∧ ofs = 24))
    (hsp : isCoreStackRange c sp 16) (hdst : isCoreStackRange c dst 8)
    (hlo : im.readWord ((sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) = lo)
    (hdec : decodeSLBlock c (mulBase c + o) 10 = some
      (shiftOps (mulBase c) (redRegRel o (Int64.ofNat ofs) r)))
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + o))
    (hx2 : st.regs.X2 = sp) (hx8 : st.regs.X8 = 38#32) (hx10 : st.regs.X10 = dst)
    (hcin : st.regs.X5.toNat ≤ 39) :
    let hi := X25519_1Bio.getSReg st r
    let sum := lo.toNat + 38 * hi.toNat + st.regs.X5.toNat
    CoreIoExec (activeCoreId c) (pureOffsTrace (mulBase c) (redRegOffs o))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im.writeWord ((dst + BitVec.ofNat 32 ofs).extractLsb' 2 10)
          (BitVec.ofNat 32 (sum % 2 ^ 32)) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + (o + 28)) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = sp ∧ s.regs.X5.toNat = sum / 2 ^ 32 ∧
        s.regs.X5.toNat ≤ 39 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = 38#32 ∧ s.regs.X10 = dst ∧ s.regs.X12 = st.regs.X12) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  rcases hdst with ⟨hdLo, hdAl, hdLt⟩
  have h4 : (Int64.ofNat ofs).toBitVec.setWidth 32 = BitVec.ofNat 32 ofs := by
    rcases hreg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hofsB : ofs ≤ 24 ∧ ofs % 4 = 0 := by
    rcases hreg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hLocSp : isLocalWordAddr (sp + (Int64.ofNat ofs).toBitVec.setWidth 32) := by
    rw [h4]
    have := bv32_add_const_toNat' (a := sp) (k := ofs) (by omega)
    exact ⟨by omega, by omega⟩
  have hStkDst : isCoreStackAddr c (dst + (Int64.ofNat ofs).toBitVec.setWidth 32) := by
    rw [h4]
    have := bv32_add_const_toNat' (a := dst) (k := ofs) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  have hpcSum : BitVec.ofNat 32 (mulBase c + o) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      4#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (mulBase c + (o + 28)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx8 hx10 hcin
  subst tr
  subst pwb
  subst hpc
  subst r2
  subst hx8
  subst r10
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + o),
     ⟨r1, sp, r3, r4, r5, r6, r7, 38#32, r9, dst, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hr := red_step_bv_eq lo (X25519_1Bio.getSReg st0 r) r5 (by omega)
  rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    have hExec := coreIoExec_of_slBlock c (mulBase c + o) 10 _ st0 im [] hdec hload rfl rfl rfl
      (by
        dsimp only [st0, shiftOps, List.map, redRegRel, SLBlockPre, MiniPre, execMini,
          X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
        exact ⟨hLocSp, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          hStkDst, trivial⟩)
    dsimp only at hExec
    rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_redReg] at hExec
    refine hExec.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', _, _⟩ => ?_
    dsimp only [st0, shiftOps, List.map, redRegRel, evalSLBlock, execMini, evalBinOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs hm
    rw [h4, hlo] at hs hm
    subst hs
    subst hm
    dsimp only [st0, X25519_1Bio.getSReg, BioRegs.get] at hr ⊢
    refine ⟨?_, hld', rfl, rfl, hpcSum, rfl, rfl, hr.2.1, hr.2.2, rfl, rfl, rfl, rfl, rfl⟩
    exact congrArg (im.writeWord _) (BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), hr.1]))

private theorem mulRedSub16_exec (c : Fin 3) (st : BioCoreState) (im : Imem) (dst : BitVec 32)
    (_hd : dst.toNat + 16 < 2 ^ 32)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x2c0))
    (hx10 : st.regs.X10 = dst + 8#32 + 8#32) :
    CoreIoExec (activeCoreId c) [(BitVec.ofNat 32 (mulBase c + 0x2c0), .pure)]
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x2c2) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X10 = dst ∧ s.regs.X12 = st.regs.X12) := by
  have hpc2c2 : BitVec.ofNat 32 (mulBase c + 0x2c0) + 2#32 = BitVec.ofNat 32 (mulBase c + 0x2c2) :=
    by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx10
  subst tr
  subst pwb
  subst hpc
  subst hx10
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x2c0),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, dst + 8#32 + 8#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hExec := coreIoExec_of_slBlock c (mulBase c + 0x2c0) 1 _ st0 im [] (dec_mulRedSub16 c)
    hload rfl rfl rfl
      (by dsimp only [st0, shiftOps, List.map, SLBlockPre, MiniPre, execMini]; exact ⟨trivial,
        trivial⟩)
  dsimp only [st0, shiftOps, List.map, evalSLBlock, execMini] at hExec
  refine hExec.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', _, _⟩ => ?_
  dsimp only [evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs
  subst hs
  subst hm
  refine ⟨rfl, hld', rfl, rfl, hpc2c2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  dsimp only
  have h16 : (-16 : Int64).toBitVec.setWidth 32 = (-16#32 : BitVec 32) := by decide
  rw [h16]
  grind

private theorem mulRedEpi_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst retPc : BitVec 32)
    (hdst : isCoreStackRange c dst 8) (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x316))
    (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp) (hx10 : st.regs.X10 = dst) :
    CoreIoExec (activeCoreId c)
      (pureOffsTrace (mulBase c) mulRedEpiOffs ++ [(BitVec.ofNat 32 (mulBase c + 0x31c), .pure)])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im.writeWord ((dst + 28#32).extractLsb' 2 10) (st.regs.X12 + st.regs.X5) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp + 64#32 ∧ s.regs.X10 = dst) := by
  rcases hdst with ⟨hdLo, hdAl, hdLt⟩
  have hpc31c : BitVec.ofNat 32 (mulBase c + 0x316) + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (mulBase c + 0x31c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hStk28 : isCoreStackAddr c (dst + (28 : Int64).toBitVec.setWidth 32) := by
    have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
    rw [h28]
    have := bv32_add_const_toNat' (a := dst) (k := 28) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx2 hx10
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r2
  subst r10
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x316),
     ⟨retPc, sp, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hEpi := coreIoExec_of_slBlock c (mulBase c + 0x316) 3 _ st0 im [] (dec_mulRedEpi c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulRedEpiRel, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨trivial, hStk28, trivial, trivial⟩)
  dsimp only at hEpi
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_mulRedEpi] at hEpi
  refine hEpi.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  dsimp only [st0, shiftOps, List.map, mulRedEpiRel, evalSLBlock, execMini, evalBinOp3,
    evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
  have hs1Pc : s1.pc = BitVec.ofNat 32 (mulBase c + 0x31c) := by rw [hs1, hpc31c]
  have hRet := coreIoExec_ret c (mulBase c + 0x31c) s1 m1 (chk_mulRet c) hld1 hnt1 hnp1 hs1Pc
  refine hRet.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst hs2
  subst hm2
  subst hs1
  subst hm1
  exact ⟨rfl, hld2, rfl, rfl,
    by dsimp only; simpa [BitVec.ofNat_toNat] using bv32_even_and_not1 hretEven retPc.isLt, rfl,
      rfl⟩

private theorem mulRed_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst retPc : BitVec 32)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : BitVec 32)
    (hsp : isCoreStackRange c sp 16) (hdst : isCoreStackRange c dst 8)
    (hdisj : rangesDisjoint sp 64 dst 32)
    (hret : im.readWord ((sp + 48#32).extractLsb' 2 10) = retPc)
    (hdstW : im.readWord ((sp + 52#32).extractLsb' 2 10) = dst)
    (hretEven : retPc.toNat % 2 = 0)
    (ht : readWords im sp 12 = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11])
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x240))
    (hx2 : st.regs.X2 = sp) :
    let full := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
      st.regs.X5, st.regs.X6, st.regs.X7, st.gpioMask]
    let out := (reduce512 (full.map BitVec.toNat)).map (BitVec.ofNat 32)
    CoreIoExec (activeCoreId c) (mulRedTrace (mulBase c))
      (fun s m => s = st ∧ m = im)
      (fun s m => m = writeWords im dst out ∧ coreImemLoaded c m ∧
        s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp + 64#32 ∧ s.regs.X10 = dst) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  rcases hdst with ⟨hdLo, hdAl, hdLt⟩
  have hRd : ∀ k (hk : k < 12),
      im.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11].getD k 0#32) := fun k hk => by
    have h1 := readWords_getElem im sp 12 k hk (by omega)
    rw [List.getD_eq_getElem?_getD, ← ht,
      List.getElem?_eq_getElem (by rw [readWords_length]; omega), Option.getD_some, h1]
  have ht0 : im.readWord (sp.extractLsb' 2 10) = t0 := by
    have := hRd 0 (by decide)
    simpa using this
  have ht7 : im.readWord ((sp + 28#32).extractLsb' 2 10) = t7 := hRd 7 (by decide)
  have hTr : mulRedTrace (mulBase c) =
      pureOffsTrace (mulBase c) mulRedTopOffs ++
      ((pureOffsTrace (mulBase c) mulRedLoAOffs ++ pureOffsTrace (mulBase c) mulRedLoBOffs ++
          [(BitVec.ofNat 32 (mulBase c + 0x2bc), .pure)]) ++
        ((pureOffsTrace (mulBase c) mulRedLoAOffs ++ pureOffsTrace (mulBase c) mulRedLoBOffs ++
            [(BitVec.ofNat 32 (mulBase c + 0x2bc), .pure)]) ++
          ([(BitVec.ofNat 32 (mulBase c + 0x2c0), .pure)] ++
            (pureOffsTrace (mulBase c) (redRegOffs 0x2c2) ++
              (pureOffsTrace (mulBase c) (redRegOffs 0x2de) ++
                (pureOffsTrace (mulBase c) (redRegOffs 0x2fa) ++
                  (pureOffsTrace (mulBase c) mulRedEpiOffs ++
                    [(BitVec.ofNat 32 (mulBase c + 0x31c), .pure)]))))))) := by
    simp only [mulRedTrace, List.append_assoc]
  rw [hTr]
  have hTop := mulRedTop_exec c st im sp dst retPc t7 ⟨hspLo, hspAl, hspLt⟩ hret hdstW ht7
    hload hnt hnp hpc hx2
  refine hTop.bind fun s0 m0 ⟨hm0, hld0, hnt0, hnp0, hpc0, hx1_0, hx2_0, hx3_0, hx4_0, hx6_0,
      hx7_0, hx8_0, hx10_0, hx11_0, hx12_0, hx5_0, hc0le⟩ => ?_
  subst m0
  have hP0 := mulRedLoPair_exec c s0 im sp dst t0 t8 t1 t9 true
    ⟨hspAl, by omega⟩ ⟨hdLo, hdAl, by omega⟩
    (hdisj.elim (fun hd => .inl (by omega)) (fun hd => .inr (by omega)))
    ht0 (hRd 1 (by decide)) (hRd 8 (by decide)) (hRd 9 (by decide))
    hld0 hnt0 hnp0 hpc0 hx4_0 hx8_0 hx10_0 hx11_0 hc0le
  refine hP0.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hx1_1, hx2_1, hx3_1, hx4_1, hx5_1,
      hc1le, hx6_1, hx7_1, hx8_1, hx10_1, hx11_1, hx12_1⟩ => ?_
  have hsp8 : isLocalWordRange (sp + 8#32) 10 := by
    have := bv32_add_const_toNat' (a := sp) (k := 8) (by omega)
    exact ⟨by omega, by omega⟩
  have hd8 : isCoreStackRange c (dst + 8#32) 2 := by
    have := bv32_add_const_toNat' (a := dst) (k := 8) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  have hdisj8 : rangesDisjoint (sp + 8#32) 40 (dst + 8#32) 8 := by
    have h1 := bv32_add_const_toNat' (a := sp) (k := 8) (by omega)
    have h2 := bv32_add_const_toNat' (a := dst) (k := 8) (by omega)
    exact hdisj.elim (fun hd => .inl (by omega)) (fun hd => .inr (by omega))
  have hm1Ag : imemAgreeOutside im m1 (dst.toNat / 4) (dst.toNat / 4 + 2) := by
    rw [hm1]
    exact imemAgreeOutside_writeWords hdAl (by omega) (by simp; omega) (by simp; omega)
  have hRd1 : ∀ k (hk : k < 12), m1.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk => by
    apply hm1Ag
    have h1 : ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp.toNat / 4 + k := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      omega
    rcases hdisj with hd | hd
    · left
      omega
    · right
      omega
  have hAddA : ∀ a b : Nat,
    sp + BitVec.ofNat 32 a + BitVec.ofNat 32 b = sp + BitVec.ofNat 32 (a + b) := by
    intro a b
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  have hP1 := mulRedLoPair_exec c s1 m1 (sp + 8#32) (dst + 8#32) t2 t10 t3 t11 false
    hsp8 hd8 hdisj8
    (by rw [hRd1 2 (by decide)]; exact hRd 2 (by decide))
    (by rw [hAddA 8 4, hRd1 3 (by decide)]; exact hRd 3 (by decide))
    (by rw [hAddA 8 32, hRd1 10 (by decide)]; exact hRd 10 (by decide))
    (by rw [hAddA 8 36, hRd1 11 (by decide)]; exact hRd 11 (by decide))
    hld1 hnt1 hnp1 hpc1 hx4_1 hx8_1 hx10_1 hx11_1 (by omega)
  refine hP1.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx1_2, hx2_2, hx3_2, _, hx5_2,
      hc2le, hx6_2, hx7_2, hx8_2, hx10_2, _, hx12_2⟩ => ?_
  have hSub16 := mulRedSub16_exec c s2 m2 dst (by omega) hld2 hnt2 hnp2 hpc2 hx10_2
  refine hSub16.bind fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx1_3, hx2_3, hx3_3, hx5_3,
      hx6_3, hx7_3, hx8_3, hx10_3, hx12_3⟩ => ?_
  subst m3
  have hs3r : s3.regs.X1 = retPc ∧ s3.regs.X2 = sp ∧ s3.regs.X3 = st.regs.X5 ∧
      s3.regs.X5 = s2.regs.X5 ∧ s3.regs.X6 = st.regs.X6 ∧ s3.regs.X7 = st.regs.X7 ∧
      s3.regs.X8 = 38#32 ∧ s3.regs.X12 = s2.regs.X12 :=
    ⟨hx1_3.trans (hx1_2.trans (hx1_1.trans hx1_0)), hx2_3.trans (hx2_2.trans (hx2_1.trans hx2_0)),
     hx3_3.trans (hx3_2.trans (hx3_1.trans hx3_0)), hx5_3,
     hx6_3.trans (hx6_2.trans (hx6_1.trans hx6_0)), hx7_3.trans (hx7_2.trans (hx7_1.trans hx7_0)),
     hx8_3.trans hx8_2, hx12_3⟩
  have hm3Ag : imemAgreeOutside im m2 (dst.toNat / 4) (dst.toNat / 4 + 4) := by
    rw [hm2]
    have h2 := imemAgreeOutside_writeWords (im := m1) (base := dst + 8#32)
      (ws := [BitVec.ofNat 32 ((t2.toNat + 38 * t10.toNat + s1.regs.X5.toNat) % 2 ^ 32),
        BitVec.ofNat 32 ((t3.toNat + 38 * t11.toNat +
          (t2.toNat + 38 * t10.toNat + s1.regs.X5.toNat) / 2 ^ 32) % 2 ^ 32)])
      (lo := dst.toNat / 4) (hi := dst.toNat / 4 + 4)
      (by have := bv32_add_const_toNat' (a := dst) (k := 8) (by omega); omega)
      (by have := bv32_add_const_toNat' (a := dst) (k := 8) (by omega); omega)
      (by
        have := bv32_add_const_toNat' (a := dst) (k := 8) (by omega)
        simp only [List.length_cons, List.length_nil]
        omega)
      (by
        have := bv32_add_const_toNat' (a := dst) (k := 8) (by omega)
        simp only [List.length_cons, List.length_nil]
        omega)
    exact imemAgreeOutside_trans (imemAgreeOutside_weaken hm1Ag (Nat.le_refl _) (by omega)) h2
  have hRdSp : ∀ (m : Imem), imemAgreeOutside im m (dst.toNat / 4) (dst.toNat / 4 + 8) →
      ∀ k (hk : k < 12), m.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im.readWord ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun m hAg k hk => by
    apply hAg
    have h1 : ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp.toNat / 4 + k := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      omega
    rcases hdisj with hd | hd
    · left
      omega
    · right
      omega
  have hR4 := mulRedReg_exec c 0x2c2 16 .x3 s3 m2 sp dst t4 (.inl ⟨rfl, rfl⟩)
    ⟨hspLo, hspAl, hspLt⟩ ⟨hdLo, hdAl, hdLt⟩
    (by rw [hRdSp m2 (imemAgreeOutside_weaken hm3Ag (Nat.le_refl _) (by omega)) 4
      (by decide)]; exact hRd 4 (by decide))
    (dec_mulRedReg4 c) hld3 hnt3 hnp3 hpc3 hs3r.2.1 hs3r.2.2.2.2.2.2.1 hx10_3
    (by rw [hs3r.2.2.2.1]; exact hc2le)
  refine hR4.bind fun s4 m4 ⟨hm4, hld4, hnt4, hnp4, hpc4, hx1_4, hx2_4, hx5_4, hc4le,
      hx6_4, hx7_4, hx8_4, hx10_4, hx12_4⟩ => ?_
  have hm4Ag : imemAgreeOutside im m4 (dst.toNat / 4) (dst.toNat / 4 + 8) := by
    rw [hm4]
    have hidx : ((dst + 16#32).extractLsb' 2 10).toNat = dst.toNat / 4 + 4 := by
      have := bv32_add_const_toNat' (a := dst) (k := 16) (by omega)
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    exact imemAgreeOutside_trans (imemAgreeOutside_weaken hm3Ag (Nat.le_refl _) (by omega))
      (imemAgreeOutside_writeWord (by omega) (by omega) _)
  have hR5 := mulRedReg_exec c 0x2de 20 .x6 s4 m4 sp dst t5 (.inr (.inl ⟨rfl, rfl⟩))
    ⟨hspLo, hspAl, hspLt⟩ ⟨hdLo, hdAl, hdLt⟩
    (by rw [hRdSp m4 hm4Ag 5 (by decide)]; exact hRd 5 (by decide))
    (dec_mulRedReg5 c) hld4 hnt4 hnp4 hpc4 hx2_4 hx8_4 hx10_4 hc4le
  refine hR5.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx1_5, hx2_5, hx5_5, hc5le,
      hx6_5, hx7_5, hx8_5, hx10_5, hx12_5⟩ => ?_
  have hm5Ag : imemAgreeOutside im m5 (dst.toNat / 4) (dst.toNat / 4 + 8) := by
    rw [hm5]
    have hidx : ((dst + 20#32).extractLsb' 2 10).toNat = dst.toNat / 4 + 5 := by
      have := bv32_add_const_toNat' (a := dst) (k := 20) (by omega)
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    exact imemAgreeOutside_trans hm4Ag (imemAgreeOutside_writeWord (by omega) (by omega) _)
  have hR6 := mulRedReg_exec c 0x2fa 24 .x7 s5 m5 sp dst t6 (.inr (.inr ⟨rfl, rfl⟩))
    ⟨hspLo, hspAl, hspLt⟩ ⟨hdLo, hdAl, hdLt⟩
    (by rw [hRdSp m5 hm5Ag 6 (by decide)]; exact hRd 6 (by decide))
    (dec_mulRedReg6 c) hld5 hnt5 hnp5 hpc5 hx2_5 hx8_5 hx10_5 hc5le
  refine hR6.bind fun s6 m6 ⟨hm6, hld6, hnt6, hnp6, hpc6, hx1_6, hx2_6, hx5_6, hc6le,
      _, _, _, hx10_6, hx12_6⟩ => ?_
  have hEpi := mulRedEpi_exec c s6 m6 sp dst retPc ⟨hdLo, hdAl, hdLt⟩ hretEven
    hld6 hnt6 hnp6 hpc6 (hx1_6.trans (hx1_5.trans (hx1_4.trans hs3r.1))) hx2_6 hx10_6
  refine hEpi.conseq (fun _ _ h => h) fun s8 m8 ⟨hm8, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩ => ?_
  have hX12 : s6.regs.X12.toNat = (t7.toNat + 38 * st.gpioMask.toNat) % 2 ^ 31 := by
    rw [hx12_6, hx12_5, hx12_4, hs3r.2.2.2.2.2.2.2, hx12_2, hx12_1]
    exact hx12_0
  have h6eq : s4.regs.X6 = st.regs.X6 := hx6_4.trans hs3r.2.2.2.2.1
  have h7eq : s5.regs.X7 = st.regs.X7 := hx7_5.trans (hx7_4.trans hs3r.2.2.2.2.2.1)
  have hmFinal : m8 = writeWords im dst
      ((reduce512 ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
        st.regs.X5, st.regs.X6, st.regs.X7,
          st.gpioMask].map BitVec.toNat)).map (BitVec.ofNat 32)) := by
    rw [hm8, hm6, hm5, hm4, hm2, hm1]
    rcases (⟨_, rfl⟩ : ∃ c0, 19 * ((t7.toNat + 38 * st.gpioMask.toNat) / 2 ^ 31) = c0) with ⟨c0,
      hc0⟩
    rcases (⟨_, rfl⟩ : ∃ s0v, t0.toNat + 38 * t8.toNat + c0 = s0v) with ⟨s0v, hs0v⟩
    rcases (⟨_, rfl⟩ : ∃ s1v, t1.toNat + 38 * t9.toNat + s0v / 2 ^ 32 = s1v) with ⟨s1v, hs1v⟩
    rcases (⟨_, rfl⟩ : ∃ s2v, t2.toNat + 38 * t10.toNat + s1v / 2 ^ 32 = s2v) with ⟨s2v, hs2v⟩
    rcases (⟨_, rfl⟩ : ∃ s3v, t3.toNat + 38 * t11.toNat + s2v / 2 ^ 32 = s3v) with ⟨s3v, hs3v⟩
    rcases (⟨_, rfl⟩ : ∃ s4v, t4.toNat + 38 * st.regs.X5.toNat + s3v / 2 ^ 32 = s4v) with ⟨s4v,
      hs4v⟩
    rcases (⟨_, rfl⟩ : ∃ s5v, t5.toNat + 38 * st.regs.X6.toNat + s4v / 2 ^ 32 = s5v) with ⟨s5v,
      hs5v⟩
    rcases (⟨_, rfl⟩ : ∃ s6v, t6.toNat + 38 * st.regs.X7.toNat + s5v / 2 ^ 32 = s6v) with ⟨s6v,
      hs6v⟩
    have hredEq : reduce512 ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
        st.regs.X5, st.regs.X6, st.regs.X7, st.gpioMask].map BitVec.toNat) =
        [s0v % 2 ^ 32, s1v % 2 ^ 32, s2v % 2 ^ 32, s3v % 2 ^ 32, s4v % 2 ^ 32, s5v % 2 ^ 32,
         s6v % 2 ^ 32, (t7.toNat + 38 * st.gpioMask.toNat) % 2 ^ 31 + s6v / 2 ^ 32] := by
      simp only [reduce512, red512Loop, List.map, List.take, List.drop, List.headD, List.tail,
        List.getD_cons_zero, List.getD_cons_succ]
      rw [hc0, hs0v, hs1v, hs2v, hs3v, hs4v, hs5v, hs6v]
      rfl
    rw [hredEq]
    dsimp only [List.map, writeWords, X25519_1Bio.getSReg,
      BioRegs.get] at hx5_1 hx5_2 hx5_4 hx5_5 hx5_6 ⊢
    rw [hx5_0, hc0, hs0v, hs1v] at hx5_1 ⊢
    rw [hx5_1, hs2v, hs3v] at hx5_2 ⊢
    rw [hs3r.2.2.1, hs3r.2.2.2.1, hx5_2, hs4v] at hx5_4 ⊢
    rw [h6eq, hx5_4, hs5v] at hx5_5 ⊢
    rw [h7eq, hx5_5, hs6v] at hx5_6 ⊢
    have hlast : s6.regs.X12 + s6.regs.X5 = BitVec.ofNat 32
        ((t7.toNat + 38 * st.gpioMask.toNat) % 2 ^ 31 + s6v / 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hX12, hx5_6, BitVec.toNat_ofNat]
    rw [hlast]
    simp only [
      show dst + 4#32 + 4#32 = dst + 8#32 by rw [BitVec.add_assoc]; rfl,
      show dst + 8#32 + 4#32 = dst + 12#32 by rw [BitVec.add_assoc]; rfl,
      show dst + 12#32 + 4#32 = dst + 16#32 by rw [BitVec.add_assoc]; rfl,
      show dst + 16#32 + 4#32 = dst + 20#32 by rw [BitVec.add_assoc]; rfl,
      show dst + 20#32 + 4#32 = dst + 24#32 by rw [BitVec.add_assoc]; rfl,
      show dst + 24#32 + 4#32 = dst + 28#32 by rw [BitVec.add_assoc]; rfl]
  exact ⟨hmFinal, hld8, hnt8, hnp8, hpc8, hx2_8, hx10_8⟩

/-! ## 2. Pass Loaders, Prologue, Transitions, & Full `fe_mul` / `fe_sqr` / `fe_mul_a_fifo` -/

private theorem mulLoad4_mem_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (aPtr : BitVec 32) (a0 a1 a2 a3 : BitVec 32)
    (ha : isLocalWordRange aPtr 4) (hNe0 : aPtr ≠ 0#32)
    (has : readWords im aPtr 4 = [a0, a1, a2, a3])
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x01c))
    (hx10 : st.regs.X10 = aPtr) :
    CoreIoExec (activeCoreId c)
      ((BitVec.ofNat 32 (mulBase c + 0x01c), .pure) :: pureOffsTrace (mulBase c) mulLoadMemOffs)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x02c) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X11 = st.regs.X11 ∧ s.regs.X12 = st.regs.X12 ∧
        s.regs.X8 = a0 ∧ s.regs.X9 = a1 ∧ s.regs.X3 = a2 ∧ s.regs.X4 = a3) := by
  rcases ha with ⟨haAl, haLt⟩
  have hRd : ∀ k (hk : k < 4),
      im.readWord ((aPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        ([a0, a1, a2, a3].getD k 0#32) := fun k hk => by
    have h1 := readWords_getElem im aPtr 4 k hk haLt
    rw [List.getD_eq_getElem?_getD, ← has,
      List.getElem?_eq_getElem (by rw [readWords_length]; omega), Option.getD_some, h1]
  have hLoc : ∀ k, k ≤ 12 → k % 4 = 0 →
    isLocalWordAddr (aPtr + (Int64.ofNat k).toBitVec.setWidth 32) := by
    intro k hk hmod
    have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    rw [h4]
    have := bv32_add_const_toNat' (a := aPtr) (k := k) (by omega)
    exact ⟨by omega, by omega⟩
  have hBrTgt :
    (BitVec.ofNat 32 (mulBase c + 0x01c) + (774 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x322) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hBrFall : BitVec.ofNat 32 (mulBase c + 0x01c) + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x020) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpc2c : BitVec.ofNat 32 (mulBase c + 0x020) + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x02c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx10
  subst tr
  subst pwb
  subst hpc
  subst r10
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x01c),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, aPtr, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hBr := coreIoExec_branch c (mulBase c + 0x01c) 0 .x10 .x0 774 4 _ _ st0 im
    (chk_mulBeqzA0 c) hBrTgt hBrFall hload rfl rfl rfl
  change CoreIoExec (activeCoreId c)
    ([(BitVec.ofNat 32 (mulBase c + 0x01c), .pure)] ++ pureOffsTrace (mulBase c) mulLoadMemOffs) _ _
  refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  have hNeB : (aPtr == 0#32) = false := beq_eq_false_iff_ne.mpr hNe0
  have hs1Eq : s1 = { st0 with pc := BitVec.ofNat 32 (mulBase c + 0x020) } := by
    rw [hs1]
    simp only [st0, branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNeB]
    rfl
  subst m1
  have hLd := coreIoExec_of_slBlock c (mulBase c + 0x020) 4 _ s1 im [] (dec_mulLoadMem c)
    hld1 hnt1 hnp1 (by rw [hs1Eq]) (by
      rw [hs1Eq]
      dsimp only [st0, shiftOps, List.map, mulLoadMemRel, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨hLoc 0 (by decide) (by decide), hLoc 4 (by decide) (by decide),
        hLoc 8 (by decide) (by decide), hLoc 12 (by decide) (by decide), trivial⟩)
  dsimp only at hLd
  rw [evalSLBlock_trace_pureRel (mulBase c) _ s1 im rfl, pureRelTrace_mulLoadMem] at hLd
  refine hLd.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  rw [hs1Eq] at hs2 hm2
  dsimp only [st0, shiftOps, List.map, mulLoadMemRel, evalSLBlock, execMini,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs2 hm2
  have ha0' : im.readWord ((aPtr + (0 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = a0 := by
    have := hRd 0 (by decide)
    simpa using this
  have ha1' : im.readWord ((aPtr + (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = a1 :=
    hRd 1 (by decide)
  have ha2' : im.readWord ((aPtr + (8 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = a2 :=
    hRd 2 (by decide)
  have ha3' : im.readWord ((aPtr + (12 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = a3 :=
    hRd 3 (by decide)
  rw [hpc2c, ha0', ha1', ha2', ha3'] at hs2
  subst hs2
  subst hm2
  exact ⟨rfl, hld2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mulLoad4_fifo_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (a0 a1 a2 a3 : BitVec 32)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x01c))
    (hx10 : st.regs.X10 = 0#32) :
    CoreIoExec (activeCoreId c)
      ((BitVec.ofNat 32 (mulBase c + 0x01c), .pure) ::
        mulFifoLoadTrace (mulBase c) (mulFifoId c) a0 a1 a2 a3)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x02c) ∧
        s.regs.X2 = st.regs.X2 ∧ s.regs.X11 = st.regs.X11 ∧ s.regs.X12 = st.regs.X12 ∧
        s.regs.X8 = a0 ∧ s.regs.X9 = a1 ∧ s.regs.X3 = a2 ∧ s.regs.X4 = a3) := by
  have hBrTgt :
    (BitVec.ofNat 32 (mulBase c + 0x01c) + (774 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x322) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hBrFall : BitVec.ofNat 32 (mulBase c + 0x01c) + 4#32 =
      BitVec.ofNat 32 (mulBase c + 0x020) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpc32a : BitVec.ofNat 32 (mulBase c + 0x322) + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (mulBase c + 0x32a) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hJTgt :
    (BitVec.ofNat 32 (mulBase c + 0x32a) + (-766 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x02c) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx10
  subst tr
  subst pwb
  subst hpc
  subst hx10
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x01c),
     ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, 0#32, r11, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hBr := coreIoExec_branch c (mulBase c + 0x01c) 0 .x10 .x0 774 4 _ _ st0 im
    (chk_mulBeqzA0 c) hBrTgt hBrFall hload rfl rfl rfl
  have hTr : (BitVec.ofNat 32 (mulBase c + 0x01c), .pure) ::
      mulFifoLoadTrace (mulBase c) (mulFifoId c) a0 a1 a2 a3 =
      [(BitVec.ofNat 32 (mulBase c + 0x01c), .pure)] ++
      ([(BitVec.ofNat 32 (mulBase c + 0x322), .fifoPop (mulFifoId c) a0),
        (BitVec.ofNat 32 (mulBase c + 0x324), .fifoPop (mulFifoId c) a1),
        (BitVec.ofNat 32 (mulBase c + 0x326), .fifoPop (mulFifoId c) a2),
        (BitVec.ofNat 32 (mulBase c + 0x328), .fifoPop (mulFifoId c) a3)] ++
       [(BitVec.ofNat 32 (mulBase c + 0x32a), .pure)]) := rfl
  rw [hTr]
  refine hBr.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  have hs1Eq : s1 = { st0 with pc := BitVec.ofNat 32 (mulBase c + 0x322) } := by
    rw [hs1]
    simp only [st0, branchTaken, X25519_1Bio.getSReg, BioRegs.get]
    rfl
  subst m1
  have hPop := coreIoExec_of_slBlock c (mulBase c + 0x322) 4 _ s1 im [a0, a1, a2, a3]
    (dec_mulLoadFifo c) hld1 hnt1 hnp1 (by rw [hs1Eq]) (by
      dsimp only [mulLoadFifoOps, SLBlockPre, MiniPre, execMini]
      exact ⟨by simp, by simp, by simp, by simp, trivial⟩)
  dsimp only [mulLoadFifoOps, evalSLBlock, execMini] at hPop
  refine hPop.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rw [hs1Eq] at hs2
  dsimp only [st0, X25519_1Bio.setSReg, BioRegs.set, List.headD, List.tail] at hs2
  have hs2Pc : s2.pc = BitVec.ofNat 32 (mulBase c + 0x32a) := by rw [hs2, hpc32a]
  have hJ := coreIoExec_jal c (mulBase c + 0x32a) .x0 (-766) 2 _ _ s2 m2
    (chk_mulJFifoGo c) rfl hJTgt hld2 hnt2 hnp2 hs2Pc
  refine hJ.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst hs3
  subst hm3
  subst hs2
  subst hm2
  exact ⟨rfl, hld3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def mulLoadTrace (c : Fin 3) (isFifo : Bool) (w0 w1 w2 w3 : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  if isFifo then
    (BitVec.ofNat 32 (mulBase c + 0x01c), .pure) ::
      mulFifoLoadTrace (mulBase c) (mulFifoId c) w0 w1 w2 w3
  else
    (BitVec.ofNat 32 (mulBase c + 0x01c), .pure) :: pureOffsTrace (mulBase c) mulLoadMemOffs

private noncomputable def mulPass1MidTrace (c : Fin 3) (isFifo : Bool) :
    List (BitVec 32 × BioIoOp) :=
  pureOffsTrace (mulBase c) mulPassChkOffs ++ [(BitVec.ofNat 32 (mulBase c + 0x22a), .pure)] ++
  pureOffsTrace (mulBase c) mulPass1SaveOffs ++ [(BitVec.ofNat 32 (mulBase c + 0x236), .pure)] ++
  (if isFifo then [] else [(BitVec.ofNat 32 (mulBase c + 0x238), .pure)]) ++
  pureOffsTrace (mulBase c) mulPass1RstOffs ++ [(BitVec.ofNat 32 (mulBase c + 0x23e), .pure)]

private noncomputable def mulPass2ExitTrace (c : Fin 3) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace (mulBase c) mulPassChkOffs ++ [(BitVec.ofNat 32 (mulBase c + 0x22a), .pure)]

private theorem mulPass1Mid_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp bPtr aPtr : BitVec 32) (isFifo : Bool)
    (haMode : if isFifo then aPtr = 0#32 else aPtr ≠ 0#32)
    (hsp : isCoreStackRange c sp 16)
    (hspA : im.readWord ((sp + 56#32).extractLsb' 2 10) = aPtr)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x224))
    (hx2 : st.regs.X2 = sp) (hx11 : st.regs.X11 = sp + 32#32) (hx12 : st.regs.X12 = bPtr + 32#32)
    (hb : bPtr.toNat + 32 < 2 ^ 32) :
    CoreIoExec (activeCoreId c) (mulPass1MidTrace c isFifo)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = writeWords im (sp + 32#32) [st.regs.X5, st.regs.X6, st.regs.X7, st.gpioMask] ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x01c) ∧
        s.regs.X2 = sp ∧ s.regs.X10 = (if isFifo then 0#32 else aPtr + 16#32) ∧
        s.regs.X11 = sp + 16#32 ∧ s.regs.X12 = bPtr) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  have hStk : ∀ k, k ≤ 44 → k % 4 = 0 →
    isCoreStackAddr c (sp + (Int64.ofNat k).toBitVec.setWidth 32) := by
    intro k hk hmod
    have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    rw [h4]
    have := bv32_add_const_toNat' (a := sp) (k := k) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  have hLoc56 : isLocalWordAddr (sp + (56 : Int64).toBitVec.setWidth 32) := by
    have h4 : (56 : Int64).toBitVec.setWidth 32 = 56#32 := rfl
    rw [h4]
    have := bv32_add_const_toNat' (a := sp) (k := 56) (by omega)
    exact ⟨by omega, by omega⟩
  have hpc22a : BitVec.ofNat 32 (mulBase c + 0x224) + 4#32 +
    2#32 = BitVec.ofNat 32 (mulBase c + 0x22a) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpc236 : BitVec.ofNat 32 (mulBase c + 0x22c) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (mulBase c + 0x236) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpc23a : BitVec.ofNat 32 (mulBase c + 0x238) + 2#32 = BitVec.ofNat 32 (mulBase c + 0x23a) :=
    by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpc23e : BitVec.ofNat 32 (mulBase c + 0x23a) + 2#32 +
    2#32 = BitVec.ofNat 32 (mulBase c + 0x23e) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBr1Tgt :
    (BitVec.ofNat 32 (mulBase c + 0x22a) + (22 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x240) := by rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hBr1Fall : BitVec.ofNat 32 (mulBase c + 0x22a) +
    2#32 = BitVec.ofNat 32 (mulBase c + 0x22c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBr2Tgt :
    (BitVec.ofNat 32 (mulBase c + 0x236) + (4 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x23a) := by rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hBr2Fall : BitVec.ofNat 32 (mulBase c + 0x236) +
    2#32 = BitVec.ofNat 32 (mulBase c + 0x238) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hJTgt :
    (BitVec.ofNat 32 (mulBase c + 0x23e) + (-546 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x01c) := by rcases fin3_eq c with rfl | rfl | rfl <;> decide
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx11 hx12
  subst tr
  subst pwb
  subst hpc
  subst r2
  subst r11
  subst r12
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x224),
     ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, r10, sp + 32#32, bPtr + 32#32, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hChk := coreIoExec_of_slBlock c (mulBase c + 0x224) 2 _ st0 im [] (dec_mulPassChk c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulPassChkRel, SLBlockPre, MiniPre,
        execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only at hChk
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_mulPassChk] at hChk
  simp only [mulPass1MidTrace, List.append_assoc]
  refine hChk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  dsimp only [st0, shiftOps, List.map, mulPassChkRel, evalSLBlock, execMini, evalBinOp3,
    evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
  have hx13z : sp + 32#32 - sp + (-32 : Int64).toBitVec.setWidth 32 = 0#32 := by
    have : sp + 32#32 - sp = 32#32 := by grind
    rw [this]
    decide
  rw [hpc22a, hx13z] at hs1
  subst m1
  have hBr1 := coreIoExec_branch c (mulBase c + 0x22a) 1 .x13 .x0 22 2 _ _ s1 im
    (chk_mulBnezPass c) hBr1Tgt hBr1Fall hld1 hnt1 hnp1 (by rw [hs1])
  refine hBr1.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rw [hs1] at hs2
  subst m2
  have hs2Eq : s2 = ⟨BitVec.ofNat 32 (mulBase c + 0x22c),
      ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, r10, sp + 32#32, bPtr + 32#32, 0#32, r14, r15⟩,
      r26, r27, false, none⟩ := by
    rw [hs2]
    simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
    rfl
  have hSv := coreIoExec_of_slBlock c (mulBase c + 0x22c) 5 _ s2 im [] (dec_mulPass1Save c)
    hld2 hnt2 hnp2 (by rw [hs2Eq]) (by
      rw [hs2Eq]
      dsimp only [shiftOps, List.map, mulPass1SaveRel, SLBlockPre, MiniPre, execMini,
        X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨hStk 32 (by decide) (by decide), hStk 36 (by decide) (by decide),
        hStk 40 (by decide) (by decide), hStk 44 (by decide) (by decide), hLoc56, trivial⟩)
  dsimp only at hSv
  rw [evalSLBlock_trace_pureRel (mulBase c) _ s2 im rfl, pureRelTrace_mulPass1Save] at hSv
  refine hSv.bind fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  rw [hs2Eq] at hs3 hm3
  dsimp only [shiftOps, List.map, mulPass1SaveRel, evalSLBlock, execMini,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs3 hm3
  have hm3eq : m3 = writeWords im (sp + 32#32) [r5, r6, r7, r26] := by
    rw [hm3]
    dsimp only [writeWords]
    simp only [
      show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
      show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
      show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
      show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
      show sp + 32#32 + 4#32 = sp + 36#32 by rw [BitVec.add_assoc]; rfl,
      show sp + 36#32 + 4#32 = sp + 40#32 by rw [BitVec.add_assoc]; rfl,
      show sp + 40#32 + 4#32 = sp + 44#32 by rw [BitVec.add_assoc]; rfl]
  have haRead : m3.readWord ((sp + (56 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = aPtr := by
    have hAg : imemAgreeOutside im m3 (sp.toNat / 4 + 8) (sp.toNat / 4 + 12) := by
      rw [hm3eq]
      exact imemAgreeOutside_writeWords
        (by have := bv32_add_const_toNat' (a := sp) (k := 32) (by omega); omega)
        (by have := bv32_add_const_toNat' (a := sp) (k := 32) (by omega); omega)
        (by simp; have := bv32_add_const_toNat' (a := sp) (k := 32) (by omega); omega)
        (by simp; have := bv32_add_const_toNat' (a := sp) (k := 32) (by omega); omega)
    have h56 : (56 : Int64).toBitVec.setWidth 32 = 56#32 := rfl
    have hidx : ((sp + 56#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 14 := by
      have := bv32_add_const_toNat' (a := sp) (k := 56) (by omega)
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [h56, hAg _ (.inr (by omega)), hspA]
  rw [← hm3, haRead, hpc236] at hs3
  have hBr2 := coreIoExec_branch c (mulBase c + 0x236) 0 .x10 .x0 4 2 _ _ s3 m3
    (chk_mulBeqzA0p1 c) hBr2Tgt hBr2Fall hld3 hnt3 hnp3 (by rw [hs3])
  refine hBr2.bind fun s4 m4 ⟨hs4, hm4, hld4, hnt4, hnp4⟩ => ?_
  rw [hs3] at hs4
  subst m4
  have hAfter : ∀ (x10v : BitVec 32), x10v = (if isFifo then 0#32 else aPtr + 16#32) →
      let s5 : BioCoreState := ⟨BitVec.ofNat 32 (mulBase c + 0x23a),
        ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, x10v, sp + 32#32, bPtr + 32#32, 0#32, r14, r15⟩,
        r26, r27, false, none⟩
      CoreIoExec (activeCoreId c)
        (pureOffsTrace (mulBase c) mulPass1RstOffs ++
          [(BitVec.ofNat 32 (mulBase c + 0x23e), .pure)])
        (fun s m => s = s5 ∧ m = m3)
        (fun s m =>
          m = writeWords im (sp + 32#32) [r5, r6, r7, r26] ∧
          coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = BitVec.ofNat 32 (mulBase c + 0x01c) ∧
          s.regs.X2 = sp ∧ s.regs.X10 = (if isFifo then 0#32 else aPtr + 16#32) ∧
          s.regs.X11 = sp + 16#32 ∧ s.regs.X12 = bPtr) := by
    intro x10v hx10v s5
    have hRst := coreIoExec_of_slBlock c (mulBase c + 0x23a) 2 _ s5 m3 [] (dec_mulPass1Rst c)
      hld4 rfl rfl rfl (by
        dsimp only [s5, shiftOps, List.map, mulPass1RstRel, SLBlockPre, MiniPre,
          execMini]; exact ⟨trivial, trivial, trivial⟩)
    dsimp only at hRst
    rw [evalSLBlock_trace_pureRel (mulBase c) _ s5 m3 rfl, pureRelTrace_mulPass1Rst] at hRst
    refine hRst.bind fun s6 m6 ⟨hs6, hm6, hld6, hnt6, hnp6⟩ => ?_
    dsimp only [s5, shiftOps, List.map, mulPass1RstRel, evalSLBlock, execMini, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs6 hm6
    rw [hpc23e] at hs6
    have hJ := coreIoExec_jal c (mulBase c + 0x23e) .x0 (-546) 2 _ _ s6 m6
      (chk_mulJPass2 c) rfl hJTgt hld6 hnt6 hnp6 (by rw [hs6])
    refine hJ.conseq (fun _ _ h => h) fun s7 m7 ⟨hs7, hm7, hld7, _, _⟩ => ?_
    subst hs7
    subst hm7
    subst hs6
    subst hm6
    exact ⟨hm3eq, hld7, rfl, rfl, rfl, rfl, hx10v, rfl, bv32_neg_add_cancel bPtr 32 hb⟩
  cases isFifo
  · dsimp only [Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append] at haMode hAfter ⊢
    have hNeB : (aPtr == 0#32) = false := beq_eq_false_iff_ne.mpr haMode
    have hs4Eq : s4 = ⟨BitVec.ofNat 32 (mulBase c + 0x238),
        ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, aPtr, sp + 32#32, bPtr + 32#32, 0#32, r14, r15⟩,
        r26, r27, false, none⟩ := by
      rw [hs4]
      simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get, hNeB]
      rfl
    have hA0 := coreIoExec_of_slBlock c (mulBase c + 0x238) 1 _ s4 m3 [] (dec_mulPass1A0 c)
      hld4 hnt4 hnp4 (by rw [hs4Eq]) (by
        dsimp only [shiftOps, List.map, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
    dsimp only at hA0
    rw [evalSLBlock_trace_pureRel (mulBase c) _ s4 m3 rfl] at hA0
    change CoreIoExec (activeCoreId c)
      ([(BitVec.ofNat 32 (mulBase c + 0x238), .pure)] ++
        (pureOffsTrace (mulBase c) mulPass1RstOffs ++
          [(BitVec.ofNat 32 (mulBase c + 0x23e), .pure)])) _ _
    refine hA0.bind fun s5 m5 ⟨hs5, hm5, _, _, _⟩ => ?_
    rw [hs4Eq] at hs5 hm5
    dsimp only [shiftOps, List.map, evalSLBlock, execMini, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs5 hm5
    rw [hpc23a] at hs5
    have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
    rw [h16] at hs5
    subst m5
    subst hs5
    exact hAfter (aPtr + 16#32) rfl
  · dsimp only [↓reduceIte, List.nil_append] at haMode hAfter ⊢
    have hs4Eq : s4 = ⟨BitVec.ofNat 32 (mulBase c + 0x23a),
        ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, 0#32, sp + 32#32, bPtr + 32#32, 0#32, r14, r15⟩,
        r26, r27, false, none⟩ := by
      rw [hs4, haMode]
      simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
      rfl
    rw [hs4Eq]
    exact hAfter 0#32 rfl

private theorem mulPass2Exit_exec (c : Fin 3) (st : BioCoreState) (im : Imem) (sp : BitVec 32)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x224))
    (hx2 : st.regs.X2 = sp) (hx11 : st.regs.X11 = sp + 48#32) :
    CoreIoExec (activeCoreId c) (mulPass2ExitTrace c)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x240) ∧
        s.regs.X2 = sp ∧ s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧
        s.regs.X7 = st.regs.X7 ∧ s.gpioMask = st.gpioMask) := by
  have hpc22a : BitVec.ofNat 32 (mulBase c + 0x224) + 4#32 +
    2#32 = BitVec.ofNat 32 (mulBase c + 0x22a) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hBrTgt :
    (BitVec.ofNat 32 (mulBase c + 0x22a) + (22 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c + 0x240) := by rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hBrFall : BitVec.ofNat 32 (mulBase c + 0x22a) + 2#32 = BitVec.ofNat 32 (mulBase c + 0x22c) :=
    by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx2 hx11
  subst tr
  subst pwb
  subst hpc
  subst r2
  subst r11
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c + 0x224),
     ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, r10, sp + 48#32, r12, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hChk := coreIoExec_of_slBlock c (mulBase c + 0x224) 2 _ st0 im [] (dec_mulPassChk c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulPassChkRel, SLBlockPre, MiniPre,
        execMini]; exact ⟨trivial, trivial, trivial⟩)
  dsimp only at hChk
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_mulPassChk] at hChk
  dsimp only [mulPass2ExitTrace]
  refine hChk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  dsimp only [st0, shiftOps, List.map, mulPassChkRel, evalSLBlock, execMini, evalBinOp3,
    evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
  have hx13v : sp + 48#32 - sp + (-32 : Int64).toBitVec.setWidth 32 = 16#32 := by
    have : sp + 48#32 - sp = 48#32 := by grind
    rw [this]
    decide
  rw [hpc22a, hx13v] at hs1
  subst m1
  have hBr := coreIoExec_branch c (mulBase c + 0x22a) 1 .x13 .x0 22 2 _ _ s1 im
    (chk_mulBnezPass c) hBrTgt hBrFall hld1 hnt1 hnp1 (by rw [hs1])
  refine hBr.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, _, _⟩ => ?_
  rw [hs1] at hs2
  subst hs2
  subst hm2
  refine ⟨rfl, hld2, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
  rfl

private theorem mulPrologue_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst aPtr bPtr retPc : BitVec 32)
    (hsp : coreStackBase c + 64 ≤ sp.toNat ∧ sp.toNat % 4 = 0 ∧ sp.toNat ≤ 0x1000)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c))
    (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp)
    (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = aPtr) (hx12 : st.regs.X12 = bPtr) :
    let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
    CoreIoExec (activeCoreId c) (pureOffsTrace (mulBase c) mulPrologueOffs)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = writeWords (writeWords im (sp' + 48#32) [retPc, dst, aPtr]) sp'
          (List.replicate 8 0#32) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x01c) ∧
        s.regs.X2 = sp' ∧ s.regs.X10 = aPtr ∧ s.regs.X11 = sp' ∧ s.regs.X12 = bPtr) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
  have hsp'Nat : sp'.toNat = sp.toNat - 64 :=
    bv32_sub_const_toNat (a := sp) (k := 64) (by omega) (by decide)
  have hStkSp' : ∀ k, k ≤ 56 → k % 4 = 0 →
    isCoreStackAddr c (sp' + (Int64.ofNat k).toBitVec.setWidth 32) := by
    intro k hk hmod
    have h4 : (Int64.ofNat k).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    rw [h4]
    have := bv32_add_const_toNat' (a := sp') (k := k) (by omega)
    exact ⟨by omega, by omega, by omega⟩
  have hpc1c : BitVec.ofNat 32 (mulBase c) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (mulBase c + 0x01c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hnt hnp hpc hx1 hx2 hx10 hx11 hx12
  subst tr
  subst pwb
  subst hpc
  subst r1
  subst r2
  subst r10
  subst r11
  subst r12
  let st0 : BioCoreState :=
    ⟨BitVec.ofNat 32 (mulBase c),
     ⟨retPc, sp, r3, r4, r5, r6, r7, r8, r9, dst, aPtr, bPtr, r13, r14, r15⟩,
     r26, r27, false, none⟩
  have hPro := coreIoExec_of_slBlock c (mulBase c + 0x000) 14 _ st0 im [] (dec_mulPrologue c)
    hload rfl rfl rfl (by
      dsimp only [st0, shiftOps, List.map, mulPrologueRel, SLBlockPre, MiniPre, execMini,
        evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
      exact ⟨trivial, hStkSp' 48 (by decide) (by decide), hStkSp' 52 (by decide) (by decide),
        hStkSp' 56 (by decide) (by decide), hStkSp' 0 (by decide) (by decide),
        hStkSp' 4 (by decide) (by decide), hStkSp' 8 (by decide) (by decide),
        hStkSp' 12 (by decide) (by decide), hStkSp' 16 (by decide) (by decide),
        hStkSp' 20 (by decide) (by decide), hStkSp' 24 (by decide) (by decide),
        hStkSp' 28 (by decide) (by decide), trivial, trivial, trivial⟩)
  dsimp only at hPro
  rw [evalSLBlock_trace_pureRel (mulBase c) _ st0 im rfl, pureRelTrace_mulPrologue] at hPro
  refine hPro.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', _, _⟩ => ?_
  dsimp only [st0, shiftOps, List.map, mulPrologueRel, evalSLBlock, execMini, evalBinOp3,
    evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs hm
  subst hs
  subst hm
  refine ⟨?_, hld', rfl, rfl, hpc1c, rfl, BitVec.zero_add aPtr, BitVec.zero_add sp', rfl⟩
  dsimp only [writeWords, List.replicate]
  generalize sp + (-64 : Int64).toBitVec.setWidth 32 = p
  simp only [BitVec.add_zero,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
    show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
    show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
    show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
    show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
    show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
    show (56 : Int64).toBitVec.setWidth 32 = 56#32 from rfl,
    show p + 4#32 + 4#32 = p + 8#32 by rw [BitVec.add_assoc]; rfl,
    show p + 8#32 + 4#32 = p + 12#32 by rw [BitVec.add_assoc]; rfl,
    show p + 12#32 + 4#32 = p + 16#32 by rw [BitVec.add_assoc]; rfl,
    show p + 16#32 + 4#32 = p + 20#32 by rw [BitVec.add_assoc]; rfl,
    show p + 20#32 + 4#32 = p + 24#32 by rw [BitVec.add_assoc]; rfl,
    show p + 24#32 + 4#32 = p + 28#32 by rw [BitVec.add_assoc]; rfl,
    show p + 48#32 + 4#32 = p + 52#32 by rw [BitVec.add_assoc]; rfl,
    show p + 52#32 + 4#32 = p + 56#32 by rw [BitVec.add_assoc]; rfl]

private noncomputable def mulCoreTrace (c : Fin 3) (isFifo : Bool) (a : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  pureOffsTrace (mulBase c) mulPrologueOffs ++
  (mulLoadTrace c isFifo (a.getD 0 0#32) (a.getD 1 0#32) (a.getD 2 0#32) (a.getD 3 0#32) ++
  (mulPassBodyTrace (mulBase c) ++
  (mulPass1MidTrace c isFifo ++
  (mulLoadTrace c isFifo (a.getD 4 0#32) (a.getD 5 0#32) (a.getD 6 0#32) (a.getD 7 0#32) ++
  (mulPassBodyTrace (mulBase c) ++
  (mulPass2ExitTrace c ++ mulRedTrace (mulBase c)))))))

private theorem map_toNat_ofNat_of_bnd (xs : List Nat) (h : Limbs32Bounded xs) :
    (xs.map (BitVec.ofNat 32)).map BitVec.toNat = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h x (.head _))]
    congr 1
    exact ih fun y hy => h y (.tail _ hy)

private theorem list_drop8_of_len12 {α : Type} (xs : List α) (d : α) (h : xs.length = 12) :
    [xs.getD 8 d, xs.getD 9 d, xs.getD 10 d, xs.getD 11 d] = xs.drop 8 := by
  match xs, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

private theorem feMulPass1_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst aPtr bPtr retPc : BitVec 32) (isFifo : Bool)
    (a0 a1 a2 a3 : BitVec 32) (b : List (BitVec 32)) (hbLen : b.length = 8)
    (hsp : coreStackBase c + 64 ≤ sp.toNat ∧ sp.toNat % 4 = 0 ∧ sp.toNat ≤ 0x1000)
    (hbRange : isLocalWordRange bPtr 8)
    (hbDisj : rangesDisjoint bPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64)
    (haCond : if isFifo then aPtr = 0#32
      else aPtr ≠ 0#32 ∧ isLocalWordRange aPtr 4 ∧
        rangesDisjoint aPtr 16 (sp + (-64 : Int64).toBitVec.setWidth 32) 64 ∧
        readWords im aPtr 4 = [a0, a1, a2, a3])
    (hbRd : readWords im bPtr 8 = b)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c))
    (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp)
    (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = aPtr) (hx12 : st.regs.X12 = bPtr) :
    let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
    let p1 := win4Pass a0.toNat a1.toNat a2.toNat a3.toNat
      (b.map BitVec.toNat) (List.replicate 8 0) 0 0 0 0
    CoreIoExec (activeCoreId c)
      (pureOffsTrace (mulBase c) mulPrologueOffs ++
        (mulLoadTrace c isFifo a0 a1 a2 a3 ++
          (mulPassBodyTrace (mulBase c) ++ mulPass1MidTrace c isFifo)))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        imemAgreeOutside im m (sp'.toNat / 4) (sp'.toNat / 4 + 16) ∧
        readWords m sp' 12 = p1.map (BitVec.ofNat 32) ∧
        readWords m (sp' + 48#32) 3 = [retPc, dst, aPtr] ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x01c) ∧
        s.regs.X2 = sp' ∧ s.regs.X10 = (if isFifo then 0#32 else aPtr + 16#32) ∧
        s.regs.X11 = sp' + 16#32 ∧ s.regs.X12 = bPtr) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
  have hsp'Nat : sp'.toNat = sp.toNat - 64 :=
    bv32_sub_const_toNat (a := sp) (k := 64) (by omega) (by decide)
  have hsp'Range : isCoreStackRange c sp' 16 := ⟨by omega, by omega, by omega⟩
  have h48 := bv32_add_const_toNat' (a := sp') (k := 48) (by omega)
  have h32 := bv32_add_const_toNat' (a := sp') (k := 32) (by omega)
  have hbDisj' : rangesDisjoint bPtr 32 sp' 64 := hbDisj
  have hPro :=
    mulPrologue_exec c st im sp dst aPtr bPtr retPc ⟨hspLo, hspAl, hspLt⟩ hload hnt hnp hpc
    hx1 hx2 hx10 hx11 hx12
  refine hPro.bind fun s0 m0 ⟨hm0eq, hld0, hnt0, hnp0, hpc0, hx2_0, hx10_0, hx11_0, hx12_0⟩ => ?_
  have hm0Ag : imemAgreeOutside im m0 (sp'.toNat / 4) (sp'.toNat / 4 + 16) := by
    rw [hm0eq]
    have h1 := imemAgreeOutside_writeWords (im := im) (base := sp' + 48#32)
      (ws := [retPc, dst, aPtr]) (lo := sp'.toNat / 4) (hi := sp'.toNat / 4 + 16)
      (by omega) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_nil]; omega)
    have h2 := imemAgreeOutside_writeWords (im := writeWords im (sp' + 48#32) [retPc, dst, aPtr])
      (base := sp') (ws := List.replicate 8 0#32) (lo := sp'.toNat / 4) (hi := sp'.toNat / 4 + 16)
      (by omega) (by omega) (by simp only [List.length_replicate]; omega)
      (by simp only [List.length_replicate]; omega)
    exact imemAgreeOutside_trans h1 h2
  have hm0Top : readWords m0 (sp' + 48#32) 3 = [retPc, dst, aPtr] := by
    have hSame : readWords (writeWords im (sp' + 48#32) [retPc, dst, aPtr]) (sp' + 48#32) 3 =
        [retPc, dst, aPtr] :=
      readWords_writeWords_same im (sp' + 48#32) [retPc, dst, aPtr] (by omega)
        (by simp only [List.length_cons, List.length_nil]; omega)
    rw [hm0eq, readWords_writeWords_disj (writeWords im (sp' + 48#32) [retPc, dst, aPtr])
      sp' (sp' + 48#32) (List.replicate 8 0#32) 3
      ⟨by omega, by simp only [List.length_replicate]; omega⟩ ⟨by omega, by omega⟩
      (by simp only [List.length_replicate]; right; omega), hSame]
  have hm0Z : readWords m0 sp' 8 = List.replicate 8 0#32 := by
    rw [hm0eq]
    have h8 : (List.replicate 8 (0#32 : BitVec 32)).length = 8 := rfl
    have h := readWords_writeWords_same (writeWords im (sp' + 48#32) [retPc, dst, aPtr])
      sp' (List.replicate 8 0#32) (by omega) (by rw [h8]; omega)
    rwa [h8] at h
  have hRdDisj : ∀ (m : Imem) (p : BitVec 32) (n : Nat),
      imemAgreeOutside im m (sp'.toNat / 4) (sp'.toNat / 4 + 16) →
      isLocalWordRange p n → rangesDisjoint p (4 * n) sp' 64 →
      readWords m p n = readWords im p n := fun m p n hAg ⟨hpAl, hpLt⟩ hd =>
    readWords_eq_of_agreeOutside hAg hpLt hpAl
      (hd.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
  have hL1 : CoreIoExec (activeCoreId c) (mulLoadTrace c isFifo a0 a1 a2 a3)
      (fun s m => s = s0 ∧ m = m0)
      (fun s m => m = m0 ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x02c) ∧
        s.regs.X2 = sp' ∧ s.regs.X11 = sp' ∧ s.regs.X12 = bPtr ∧
        s.regs.X8 = a0 ∧ s.regs.X9 = a1 ∧ s.regs.X3 = a2 ∧ s.regs.X4 = a3) := by
    cases isFifo
    · dsimp only [mulLoadTrace, Bool.false_eq_true, ↓reduceIte] at haCond ⊢
      rcases haCond with ⟨haNe0, haRange, haDisj, haRd⟩
      have ha1 : readWords m0 aPtr 4 = [a0, a1, a2, a3] := by
        rw [hRdDisj m0 aPtr 4 hm0Ag haRange haDisj, haRd]
      exact (mulLoad4_mem_exec c s0 m0 aPtr a0 a1 a2 a3 haRange haNe0 ha1
        hld0 hnt0 hnp0 hpc0 hx10_0).conseq (fun _ _ h => h) fun s m h => by
          rw [hx2_0, hx11_0, hx12_0] at h
          exact h
    · dsimp only [mulLoadTrace, ↓reduceIte] at haCond ⊢
      exact (mulLoad4_fifo_exec c s0 m0 a0 a1 a2 a3 hld0 hnt0 hnp0 hpc0
        (hx10_0.trans haCond)).conseq (fun _ _ h => h) fun s m h => by
          rw [hx2_0, hx11_0, hx12_0] at h
          exact h
  refine hL1.bind fun s1 m1 ⟨hm1, hld1, hnt1, hnp1, hpc1, hx2_1, hx11_1, hx12_1,
      hx8_1, hx9_1, hx3_1, hx4_1⟩ => ?_
  subst m1
  have hb0 : readWords m0 bPtr 8 = b := by rw [hRdDisj m0 bPtr 8 hm0Ag hbRange hbDisj, hbRd]
  have hP1 := win4Pass_exec c s1 m0 bPtr sp' b (List.replicate 8 0#32)
    hbRange ⟨hsp'Range.1, hsp'Range.2.1, by omega⟩
    (hbDisj'.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
    hb0 hm0Z hld1 hnt1 hnp1 hpc1 hx12_1 hx11_1
  refine hP1.bind fun s2 m2 ⟨hm2, hld2, hnt2, hnp2, hpc2, hx2_2, hx11_2, hx12_2,
      hx5_2, hx6_2, hx7_2, hx26_2⟩ => ?_
  rw [hx8_1, hx9_1, hx3_1, hx4_1] at hm2 hx5_2 hx6_2 hx7_2 hx26_2
  rcases (⟨_, rfl⟩ : ∃ p1, win4Pass a0.toNat a1.toNat a2.toNat a3.toNat
    (b.map BitVec.toNat) (List.replicate 8 0) 0 0 0 0 = p1) with ⟨p1, hp1_eq⟩
  have hp1Meta := win4Pass_correct a0.toNat a1.toNat a2.toNat a3.toNat
    (b.map BitVec.toNat) (List.replicate 8 0) 0 0 0 0 a0.isLt a1.isLt a2.isLt a3.isLt
    (limbs32Bounded_map_toNat b) (by intro x hx; simp only [List.mem_replicate] at hx; omega)
    (by simp [hbLen]) (by decide) (by decide) (by decide) (by decide)
  rw [hp1_eq] at hp1Meta
  have hRepMap : (List.replicate 8 (0#32 : BitVec 32)).map BitVec.toNat = List.replicate 8 0 := rfl
  rw [hRepMap, hp1_eq] at hm2 hx5_2 hx6_2 hx7_2 hx26_2
  have hp1L : (p1.map (BitVec.ofNat 32)).length = 12 := by simp [hp1Meta.1, hbLen]
  have hL8 : ((p1.map (BitVec.ofNat 32)).take 8).length = 8 := by simp [hp1L]
  have hm2Ag0 : imemAgreeOutside m0 m2 (sp'.toNat / 4) (sp'.toNat / 4 + 8) := by
    rw [hm2]
    exact imemAgreeOutside_writeWords hsp'Range.2.1 (by omega)
      (by rw [hL8]; omega) (by rw [hL8]; omega)
  have hm2Top : readWords m2 (sp' + 48#32) 3 = [retPc, dst, aPtr] := by
    rw [readWords_eq_of_agreeOutside hm2Ag0 (by omega) (by omega) (.inr (by omega)), hm0Top]
  have hm2A : m2.readWord ((sp' + 56#32).extractLsb' 2 10) = aPtr := by
    have h1 := congrArg (fun l => l.getD 2 0#32) hm2Top
    simp only [readWords, List.getD_cons_zero, List.getD_cons_succ, BitVec.add_assoc] at h1
    simpa [show (48#32 : BitVec 32) + (4#32 + 4#32) = 56#32 from rfl] using h1
  have haMode : if isFifo then aPtr = 0#32 else aPtr ≠ 0#32 := by
    cases isFifo
    · exact haCond.1
    · exact haCond
  have hMid := mulPass1Mid_exec c s2 m2 sp' bPtr aPtr isFifo haMode hsp'Range hm2A
    hld2 hnt2 hnp2 hpc2 (hx2_2.trans hx2_1) hx11_2 hx12_2 (by have := hbRange.2; omega)
  refine hMid.conseq (fun _ _ h => h) fun s3 m3 ⟨hm3, hld3, hnt3, hnp3, hpc3, hx2_3, hx10_3,
      hx11_3, hx12_3⟩ => ?_
  have h3Ag : imemAgreeOutside m2 m3 (sp'.toNat / 4 + 8) (sp'.toNat / 4 + 12) := by
    rw [hm3]
    exact imemAgreeOutside_writeWords (by omega) (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hm3Ag : imemAgreeOutside im m3 (sp'.toNat / 4) (sp'.toNat / 4 + 16) :=
    imemAgreeOutside_trans hm0Ag (imemAgreeOutside_trans
      (imemAgreeOutside_weaken hm2Ag0 (Nat.le_refl _) (by omega))
      (imemAgreeOutside_weaken h3Ag (by omega) (by omega)))
  have hm3Top : readWords m3 (sp' + 48#32) 3 = [retPc, dst, aPtr] := by
    rw [readWords_eq_of_agreeOutside h3Ag (by omega) (by omega) (.inr (by omega)), hm2Top]
  have hp1WsEq : readWords m3 sp' 12 = p1.map (BitVec.ofNat 32) := by
    have hTail4 : [s2.regs.X5, s2.regs.X6, s2.regs.X7, s2.gpioMask] =
        (p1.map (BitVec.ofNat 32)).drop 8 := by
      rw [hx5_2, hx6_2, hx7_2, hx26_2]
      exact list_drop8_of_len12 _ 0#32 hp1L
    have hW12 : m3 = writeWords m0 sp' (p1.map (BitVec.ofNat 32)) := by
      have hApp := writeWords_append m0 sp' ((p1.map (BitVec.ofNat 32)).take 8)
        ((p1.map (BitVec.ofNat 32)).drop 8)
      rw [List.take_append_drop, hL8] at hApp
      rw [hm3, hTail4, hm2, hApp]
    rw [hW12]
    have := readWords_writeWords_same m0 sp' (p1.map (BitVec.ofNat 32))
      hsp'Range.2.1 (by rw [hp1L]; omega)
    rwa [hp1L] at this
  rw [hp1_eq]
  exact ⟨hm3Ag, hp1WsEq, hm3Top, hld3, hnt3, hnp3, hpc3, hx2_3, hx10_3, hx11_3, hx12_3⟩

private theorem feMulPass2_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst aPtr bPtr retPc : BitVec 32) (isFifo : Bool)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) (b : List (BitVec 32)) (p1 : List Nat)
    (hbLen : b.length = 8)
    (hp1_eq : win4Pass a0.toNat a1.toNat a2.toNat a3.toNat (b.map BitVec.toNat)
      (List.replicate 8 0) 0 0 0 0 = p1)
    (hsp : coreStackBase c + 64 ≤ sp.toNat ∧ sp.toNat % 4 = 0 ∧ sp.toNat ≤ 0x1000)
    (hdst : isCoreStackRange c dst 8)
    (hdstDisj : rangesDisjoint (sp + (-64 : Int64).toBitVec.setWidth 32) 64 dst 32)
    (hbRange : isLocalWordRange bPtr 8)
    (hbDisj : rangesDisjoint bPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64)
    (haCond : if isFifo then True
      else aPtr + 16#32 ≠ 0#32 ∧ isLocalWordRange (aPtr + 16#32) 4 ∧
        readWords im (aPtr + 16#32) 4 = [a4, a5, a6, a7])
    (hbRd : readWords im bPtr 8 = b)
    (hp1Rd : readWords im (sp + (-64 : Int64).toBitVec.setWidth 32) 12 = p1.map (BitVec.ofNat 32))
    (htopRd : readWords im (sp + (-64 : Int64).toBitVec.setWidth 32 + 48#32) 3 = [retPc, dst, aPtr])
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c + 0x01c))
    (hx2 : st.regs.X2 = sp + (-64 : Int64).toBitVec.setWidth 32)
    (hx10 : st.regs.X10 = if isFifo then 0#32 else aPtr + 16#32)
    (hx11 : st.regs.X11 = sp + (-64 : Int64).toBitVec.setWidth 32 + 16#32)
    (hx12 : st.regs.X12 = bPtr) :
    let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
    CoreIoExec (activeCoreId c)
      (mulLoadTrace c isFifo a4 a5 a6 a7 ++
        (mulPassBodyTrace (mulBase c) ++ (mulPass2ExitTrace c ++ mulRedTrace (mulBase c))))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = feMulWords [a0, a1, a2, a3, a4, a5, a6, a7] b ∧
        (∀ idx : BitVec 10,
          ¬ (sp'.toNat / 4 ≤ idx.toNat ∧ idx.toNat < sp'.toNat / 4 + 16) →
          ¬ (dst.toNat / 4 ≤ idx.toNat ∧ idx.toNat < dst.toNat / 4 + 8) →
          m.readWord idx = im.readWord idx) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp ∧ s.regs.X10 = dst) := by
  rcases hsp with ⟨hspLo, hspAl, hspLt⟩
  let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
  have hsp'Nat : sp'.toNat = sp.toNat - 64 :=
    bv32_sub_const_toNat (a := sp) (k := 64) (by omega) (by decide)
  have hsp'Range : isCoreStackRange c sp' 16 := ⟨by omega, by omega, by omega⟩
  have hsp'Add64 : sp' + 64#32 = sp := bv32_add_neg_cancel sp 64 (by omega) (by decide)
  have hsp'16Nat := bv32_add_const_toNat' (a := sp') (k := 16) (by omega)
  have h48 := bv32_add_const_toNat' (a := sp') (k := 48) (by omega)
  have hbDisj' : rangesDisjoint bPtr 32 sp' 64 := hbDisj
  have hp1Meta := win4Pass_correct a0.toNat a1.toNat a2.toNat a3.toNat
    (b.map BitVec.toNat) (List.replicate 8 0) 0 0 0 0 a0.isLt a1.isLt a2.isLt a3.isLt
    (limbs32Bounded_map_toNat b) (by intro x hx; simp only [List.mem_replicate] at hx; omega)
    (by simp [hbLen]) (by decide) (by decide) (by decide) (by decide)
  rw [hp1_eq] at hp1Meta
  have hL2 : CoreIoExec (activeCoreId c) (mulLoadTrace c isFifo a4 a5 a6 a7)
      (fun s m => s = st ∧ m = im)
      (fun s m => m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (mulBase c + 0x02c) ∧
        s.regs.X2 = sp' ∧ s.regs.X11 = sp' + 16#32 ∧ s.regs.X12 = bPtr ∧
        s.regs.X8 = a4 ∧ s.regs.X9 = a5 ∧ s.regs.X3 = a6 ∧ s.regs.X4 = a7) := by
    cases isFifo
    · dsimp only [mulLoadTrace, Bool.false_eq_true, ↓reduceIte] at haCond hx10 ⊢
      rcases haCond with ⟨ha16Ne0, ha16Range, ha2⟩
      exact (mulLoad4_mem_exec c st im (aPtr + 16#32) a4 a5 a6 a7 ha16Range ha16Ne0 ha2
        hload hnt hnp hpc hx10).conseq (fun _ _ h => h) fun s m h => by
          rw [hx2, hx11, hx12] at h
          exact h
    · dsimp only [mulLoadTrace, ↓reduceIte] at hx10 ⊢
      exact (mulLoad4_fifo_exec c st im a4 a5 a6 a7 hload hnt hnp hpc hx10).conseq
        (fun _ _ h => h) fun s m h => by
          rw [hx2, hx11, hx12] at h
          exact h
  refine hL2.bind fun s4 m4 ⟨hm4, hld4, hnt4, hnp4, hpc4, hx2_4, hx11_4, hx12_4,
      hx8_4, hx9_4, hx3_4, hx4_4⟩ => ?_
  subst m4
  have hp1Split : readWords im sp' 12 = readWords im sp' 4 ++ readWords im (sp' + 16#32) 8 := by
    simpa [BitVec.add_assoc] using (readWords_append im sp' 4 8 (by omega))
  rw [hp1Rd] at hp1Split
  have hp1Lo4 : readWords im sp' 4 = (p1.map (BitVec.ofNat 32)).take 4 := by
    have := congrArg (List.take 4) hp1Split
    simpa [readWords_length] using this.symm
  have hp1Hi8 : readWords im (sp' + 16#32) 8 = (p1.map (BitVec.ofNat 32)).drop 4 := by
    have := congrArg (List.drop 4) hp1Split
    simpa [readWords_length] using this.symm
  have hP2 := win4Pass_exec c s4 im bPtr (sp' + 16#32) b ((p1.map (BitVec.ofNat 32)).drop 4)
    hbRange ⟨by omega, by omega, by omega⟩
    (hbDisj'.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))
    hbRd hp1Hi8 hld4 hnt4 hnp4 hpc4 hx12_4 hx11_4
  refine hP2.bind fun s5 m5 ⟨hm5, hld5, hnt5, hnp5, hpc5, hx2_5, hx11_5, _,
      hx5_5, hx6_5, hx7_5, hx26_5⟩ => ?_
  rw [hx8_4, hx9_4, hx3_4, hx4_4] at hm5 hx5_5 hx6_5 hx7_5 hx26_5
  have hp1DropMap : ((p1.map (BitVec.ofNat 32)).drop 4).map BitVec.toNat = p1.drop 4 := by
    rw [← List.map_drop]
    exact map_toNat_ofNat_of_bnd (p1.drop 4) fun x hx => hp1Meta.2.1 x (List.mem_of_mem_drop hx)
  rcases (⟨_, rfl⟩ : ∃ p2, win4Pass a4.toNat a5.toNat a6.toNat a7.toNat
    (b.map BitVec.toNat) (p1.drop 4) 0 0 0 0 = p2) with ⟨p2, hp2_eq⟩
  rw [hp1DropMap, hp2_eq] at hm5 hx5_5 hx6_5 hx7_5 hx26_5
  have hp2Meta := win4Pass_correct a4.toNat a5.toNat a6.toNat a7.toNat
    (b.map BitVec.toNat) (p1.drop 4) 0 0 0 0 a4.isLt a5.isLt a6.isLt a7.isLt
    (limbs32Bounded_map_toNat b) (fun x hx => hp1Meta.2.1 x (List.mem_of_mem_drop hx))
    (by simp [hp1Meta.1, hbLen]) (by decide) (by decide) (by decide) (by decide)
  rw [hp2_eq] at hp2Meta
  have hEx := mulPass2Exit_exec c s5 m5 sp' hld5 hnt5 hnp5 hpc5 (hx2_5.trans hx2_4)
    (by rw [hx11_5, BitVec.add_assoc]; rfl)
  refine hEx.bind fun s6 m6 ⟨hm6, hld6, hnt6, hnp6, hpc6, hx2_6, hx5_6, hx6_6, hx7_6, hx26_6⟩ => ?_
  subst m6
  have hp2L8 : ((p2.map (BitVec.ofNat 32)).take 8).length = 8 := by simp [hp2Meta.1, hbLen]
  have hm5Ag4 : imemAgreeOutside im m5 (sp'.toNat / 4 + 4) (sp'.toNat / 4 + 12) := by
    rw [hm5]
    exact imemAgreeOutside_writeWords (by omega) (by omega)
      (by rw [hp2L8]; omega) (by rw [hp2L8]; omega)
  have hm5Top : readWords m5 (sp' + 48#32) 3 = [retPc, dst, aPtr] := by
    rw [readWords_eq_of_agreeOutside hm5Ag4 (by omega) (by omega) (.inr (by omega)), htopRd]
  have hm5Ret : m5.readWord ((sp' + 48#32).extractLsb' 2 10) = retPc := by
    have h1 := congrArg (fun l => l.getD 0 0#32) hm5Top
    simpa only [readWords, List.getD_cons_zero] using h1
  have hm5Dst : m5.readWord ((sp' + 52#32).extractLsb' 2 10) = dst := by
    have h1 := congrArg (fun l => l.getD 1 0#32) hm5Top
    simp only [readWords, List.getD_cons_zero, List.getD_cons_succ, BitVec.add_assoc] at h1
    simpa [show (48#32 : BitVec 32) + 4#32 = 52#32 from rfl] using h1
  have hProdEq : feMulWin4Prod ([a0, a1, a2, a3, a4, a5, a6, a7].map BitVec.toNat)
      (b.map BitVec.toNat) = p1.take 4 ++ p2 := by
    simp only [feMulWin4Prod, List.map, List.getD_cons_zero, List.getD_cons_succ]
    rw [hp1_eq, hp2_eq]
  have hm5Limbs : readWords m5 sp' 12 = ((p1.take 4 ++ p2).take 12).map (BitVec.ofNat 32) := by
    have h1 : readWords m5 sp' 12 = readWords m5 sp' 4 ++ readWords m5 (sp' + 16#32) 8 := by
      simpa [BitVec.add_assoc] using (readWords_append m5 sp' 4 8 (by omega))
    have hL4 : readWords m5 sp' 4 = (p1.map (BitVec.ofNat 32)).take 4 := by
      rw [hm5, readWords_writeWords_disj im (sp' + 16#32) sp' _ 4
        ⟨by omega, by rw [hp2L8]; omega⟩ ⟨hsp'Range.2.1, by omega⟩ (.inl (by omega)), hp1Lo4]
    have hH8 : readWords m5 (sp' + 16#32) 8 = (p2.map (BitVec.ofNat 32)).take 8 := by
      rw [hm5]
      have := readWords_writeWords_same im (sp' + 16#32) ((p2.map (BitVec.ofNat 32)).take 8)
        (by omega) (by rw [hp2L8]; omega)
      rwa [hp2L8] at this
    rw [h1, hL4, hH8]
    simp [List.take_append, List.map_append, List.map_take, List.take_take, hp1Meta.1, hbLen]
  have hFullLen : (((p1.take 4 ++ p2).take 12).map (BitVec.ofNat 32)).length = 12 := by
    simp [List.length_map, List.length_take, hp1Meta.1, hp2Meta.1, hbLen]
  match hml : ((p1.take 4 ++ p2).take 12).map (BitVec.ofNat 32), hFullLen with
  | [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11], _ =>
    rw [hml] at hm5Limbs
    have hRed := mulRed_exec c s6 m5 sp' dst retPc t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
      hsp'Range hdst hdstDisj hm5Ret hm5Dst hretEven hm5Limbs hld6 hnt6 hnp6 hpc6 hx2_6
    refine hRed.conseq (fun _ _ h => h) fun sE mE ⟨hmE, hldE, hntE, hnpE, hpcE, hx2E, hx10E⟩ => ?_
    have hFullEq : [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
        s6.regs.X5, s6.regs.X6, s6.regs.X7, s6.gpioMask] =
        (p1.take 4 ++ p2).map (BitVec.ofNat 32) := by
      have hLast4 : [s6.regs.X5, s6.regs.X6, s6.regs.X7, s6.gpioMask] =
          ((p1.take 4 ++ p2).map (BitVec.ofNat 32)).drop 12 := by
        rw [hx5_6, hx6_6, hx7_6, hx26_6, hx5_5, hx6_5, hx7_5, hx26_5,
          List.map_append, List.drop_append]
        have hL4 : ((p1.take 4).map (BitVec.ofNat 32)).length = 4 := by
          simp [hp1Meta.1, hbLen]
        rw [List.drop_of_length_le (by omega), List.nil_append, hL4]
        have hp2L : (p2.map (BitVec.ofNat 32)).length = 12 := by simp [hp2Meta.1, hbLen]
        exact list_drop8_of_len12 _ 0#32 hp2L
      have h12 : [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11] =
          ((p1.take 4 ++ p2).map (BitVec.ofNat 32)).take 12 := by
        rw [← hml, List.map_take]
      have hTD := List.take_append_drop 12 ((p1.take 4 ++ p2).map (BitVec.ofNat 32))
      rw [← h12, ← hLast4] at hTD
      exact hTD
    have hFullMap : ([t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
        s6.regs.X5, s6.regs.X6, s6.regs.X7, s6.gpioMask].map BitVec.toNat) = p1.take 4 ++ p2 := by
      rw [hFullEq]
      exact map_toNat_ofNat_of_bnd (p1.take 4 ++ p2) fun x hx =>
        (List.mem_append.mp hx).elim
          (fun h => hp1Meta.2.1 x (List.mem_of_mem_take h)) (hp2Meta.2.1 x)
    have hmEF : mE = writeWords m5 dst (feMulWords [a0, a1, a2, a3, a4, a5, a6, a7] b) := by
      rw [hmE, hFullMap, ← hProdEq]
      rfl
    have hOutLen : (feMulWords [a0, a1, a2, a3, a4, a5, a6, a7] b).length = 8 :=
      (feMulWords_spec _ b rfl hbLen).1
    refine ⟨?_, ?_, hldE, hntE, hnpE, hpcE, by rw [hx2E, hsp'Add64], hx10E⟩
    · rw [hmEF]
      have := readWords_writeWords_same m5 dst (feMulWords [a0, a1, a2, a3, a4, a5, a6, a7] b)
        hdst.2.1 (by rw [hOutLen]; exact hdst.2.2)
      rwa [hOutLen] at this
    · intro idx hnotSp hnotDst
      have hdAl := hdst.2.1
      have hnotSp' : ¬ (sp'.toNat / 4 ≤ idx.toNat ∧ idx.toNat < sp'.toNat / 4 + 16) := hnotSp
      have hDstAg := imemAgreeOutside_writeWords (im := m5) (base := dst)
        (ws := feMulWords [a0, a1, a2, a3, a4, a5, a6, a7] b)
        (lo := dst.toNat / 4) (hi := dst.toNat / 4 + 8)
        hdAl (by omega) (by rw [hOutLen]; omega) (by rw [hOutLen]; exact hdst.2.2)
      have hm5Ag :=
        imemAgreeOutside_weaken hm5Ag4 (lo' := sp'.toNat / 4) (hi' := sp'.toNat / 4 + 16)
        (by omega) (by omega)
      rw [hmEF, hDstAg idx (by omega), hm5Ag idx (by omega)]

private theorem feMulCore_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst aPtr bPtr retPc : BitVec 32) (isFifo : Bool)
    (a b : List (BitVec 32))
    (haLen : a.length = 8) (hbLen : b.length = 8)
    (hsp : coreStackBase c + 64 ≤ sp.toNat ∧ sp.toNat % 4 = 0 ∧ sp.toNat ≤ 0x1000)
    (hdst : isCoreStackRange c dst 8)
    (hdstDisj : rangesDisjoint (sp + (-64 : Int64).toBitVec.setWidth 32) 64 dst 32)
    (hbRange : isLocalWordRange bPtr 8)
    (hbDisj : rangesDisjoint bPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64)
    (haCond : if isFifo then aPtr = 0#32
      else aPtr ≠ 0#32 ∧ isLocalWordRange aPtr 8 ∧
        rangesDisjoint aPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64 ∧
        readWords im aPtr 8 = a)
    (hbRd : readWords im bPtr 8 = b)
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c))
    (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp)
    (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = aPtr) (hx12 : st.regs.X12 = bPtr) :
    let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
    CoreIoExec (activeCoreId c) (mulCoreTrace c isFifo a)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = feMulWords a b ∧
        (∀ idx : BitVec 10,
          ¬ (sp'.toNat / 4 ≤ idx.toNat ∧ idx.toNat < sp'.toNat / 4 + 16) →
          ¬ (dst.toNat / 4 ≤ idx.toNat ∧ idx.toNat < dst.toNat / 4 + 8) →
          m.readWord idx = im.readWord idx) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp ∧ s.regs.X10 = dst) := by
  let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
  have hsp'Nat : sp'.toNat = sp.toNat - 64 :=
    bv32_sub_const_toNat (a := sp) (k := 64) (by omega) (by decide)
  have hbDisj' : rangesDisjoint bPtr 32 sp' 64 := hbDisj
  match hal : a, haLen with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    subst hal
    have hTr : mulCoreTrace c isFifo [a0, a1, a2, a3, a4, a5, a6, a7] =
        (pureOffsTrace (mulBase c) mulPrologueOffs ++
          (mulLoadTrace c isFifo a0 a1 a2 a3 ++
            (mulPassBodyTrace (mulBase c) ++ mulPass1MidTrace c isFifo))) ++
        (mulLoadTrace c isFifo a4 a5 a6 a7 ++
          (mulPassBodyTrace (mulBase c) ++ (mulPass2ExitTrace c ++ mulRedTrace (mulBase c)))) := by
      simp only [mulCoreTrace, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc]
    rw [hTr]
    have haCond1 : if isFifo then aPtr = 0#32
        else aPtr ≠ 0#32 ∧ isLocalWordRange aPtr 4 ∧
          rangesDisjoint aPtr 16 sp' 64 ∧ readWords im aPtr 4 = [a0, a1, a2, a3] := by
      cases isFifo
      · rcases haCond with ⟨hNe, ⟨hAl, hLt⟩, hDisj, hRd⟩
        have hDisj' : rangesDisjoint aPtr 32 sp' 64 := hDisj
        have hSp := readWords_split4 im aPtr
        rw [hRd] at hSp
        refine ⟨hNe, ⟨hAl, by omega⟩,
          hDisj'.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)), ?_⟩
        have := congrArg (List.take 4) hSp
        simpa [readWords_length] using this.symm
      · exact haCond
    have hP1 := feMulPass1_exec c st im sp dst aPtr bPtr retPc isFifo a0 a1 a2 a3 b hbLen
      hsp hbRange hbDisj haCond1 hbRd hload hnt hnp hpc hx1 hx2 hx10 hx11 hx12
    refine hP1.bind fun s3 m3 ⟨hm3Ag, hp1Rd, htopRd, hld3, hnt3, hnp3, hpc3, hx2_3, hx10_3,
        hx11_3, hx12_3⟩ => ?_
    have hm3Ag' : imemAgreeOutside im m3 (sp'.toNat / 4) (sp'.toNat / 4 + 16) := hm3Ag
    have hbAl := hbRange.1
    have hspAl := hsp.2.1
    have hb3 : readWords m3 bPtr 8 = b := by
      rw [readWords_eq_of_agreeOutside hm3Ag' hbRange.2 hbAl
        (hbDisj'.elim (fun h => .inl (by omega)) (fun h => .inr (by omega))), hbRd]
    have haCond2 : if isFifo then True
        else aPtr + 16#32 ≠ 0#32 ∧ isLocalWordRange (aPtr + 16#32) 4 ∧
          readWords m3 (aPtr + 16#32) 4 = [a4, a5, a6, a7] := by
      cases isFifo
      · rcases haCond with ⟨_, ⟨hAl, hLt⟩, hDisj, hRd⟩
        have hDisj' : rangesDisjoint aPtr 32 sp' 64 := hDisj
        have h16 := bv32_add_const_toNat' (a := aPtr) (k := 16) (by omega)
        have hSp := readWords_split4 im aPtr
        rw [hRd] at hSp
        refine ⟨by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega,
          ⟨by omega, by omega⟩, ?_⟩
        rw [readWords_eq_of_agreeOutside hm3Ag' (by omega) (by omega)
          (hDisj'.elim (fun h => .inl (by omega)) (fun h => .inr (by omega)))]
        have := congrArg (List.drop 4) hSp
        simpa [readWords_length] using this.symm
      · trivial
    have hP2 := feMulPass2_exec c s3 m3 sp dst aPtr bPtr retPc isFifo a0 a1 a2 a3 a4 a5 a6 a7 b _
      hbLen rfl hsp hdst hdstDisj hbRange hbDisj haCond2 hb3 hp1Rd htopRd hretEven
      hld3 hnt3 hnp3 hpc3 hx2_3 hx10_3 hx11_3 hx12_3
    refine hP2.conseq
      (fun _ _ h => h) fun sE mE ⟨hOut, hAgE, hldE, hntE, hnpE, hpcE, hx2E, hx10E⟩ =>
      ⟨hOut, fun idx h1 h2 => (hAgE idx h1 h2).trans (hm3Ag' idx (by
        have h1' : ¬ (sp'.toNat / 4 ≤ idx.toNat ∧ idx.toNat < sp'.toNat / 4 + 16) := h1
        omega)), hldE, hntE, hnpE, hpcE, hx2E, hx10E⟩

@[expose] public section

/-! ## 3. Public Parametric `CoreIoExec` Theorems for `fe_mul`, `fe_sqr`, & `fe_mul_a_fifo` -/

/-- Full parametric `CoreIoExec` specification for `fe_mul` across ALL 3 cores `c : Fin 3`. -/
theorem feMul_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst aPtr bPtr retPc : BitVec 32) (a b : List (BitVec 32))
    (haLen : a.length = 8) (hbLen : b.length = 8)
    (hsp : coreStackBase c + 64 ≤ sp.toNat ∧ sp.toNat % 4 = 0 ∧ sp.toNat ≤ 0x1000)
    (hdst : isCoreStackRange c dst 8)
    (hdstDisj : rangesDisjoint (sp + (-64 : Int64).toBitVec.setWidth 32) 64 dst 32)
    (haRange : isLocalWordRange aPtr 8) (haNe0 : aPtr ≠ 0#32)
    (haDisj : rangesDisjoint aPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64)
    (hbRange : isLocalWordRange bPtr 8)
    (hbDisj : rangesDisjoint bPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64)
    (haRd : readWords im aPtr 8 = a) (hbRd : readWords im bPtr 8 = b)
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulBase c))
    (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp)
    (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = aPtr) (hx12 : st.regs.X12 = bPtr) :
    let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
    CoreIoExec (activeCoreId c) (feMulMemTrace c)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = feMulWords a b ∧
        (∀ idx : BitVec 10,
          ¬ (sp'.toNat / 4 ≤ idx.toNat ∧ idx.toNat < sp'.toNat / 4 + 16) →
          ¬ (dst.toNat / 4 ≤ idx.toNat ∧ idx.toNat < dst.toNat / 4 + 8) →
          m.readWord idx = im.readWord idx) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp ∧ s.regs.X10 = dst) := by
  have h := feMulCore_exec c st im sp dst aPtr bPtr retPc false a b haLen hbLen
    hsp hdst hdstDisj hbRange hbDisj ⟨haNe0, haRange, haDisj, haRd⟩ hbRd hretEven
    hload hnt hnp hpc hx1 hx2 hx10 hx11 hx12
  have hTr : feMulMemTrace c = mulCoreTrace c false a := by
    simp only [feMulMemTrace, mulCoreTrace, mulLoadTrace, mulPass1MidTrace, mulPass2ExitTrace,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  exact h

/-- Full parametric `CoreIoExec` specification for `fe_sqr` across ALL 3 cores `c : Fin 3`. -/
theorem feSqr_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst aPtr retPc : BitVec 32) (a : List (BitVec 32))
    (haLen : a.length = 8)
    (hsp : coreStackBase c + 64 ≤ sp.toNat ∧ sp.toNat % 4 = 0 ∧ sp.toNat ≤ 0x1000)
    (hdst : isCoreStackRange c dst 8)
    (hdstDisj : rangesDisjoint (sp + (-64 : Int64).toBitVec.setWidth 32) 64 dst 32)
    (haRange : isLocalWordRange aPtr 8) (haNe0 : aPtr ≠ 0#32)
    (haDisj : rangesDisjoint aPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64)
    (haRd : readWords im aPtr 8 = a)
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (sqrBase c))
    (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp)
    (hx10 : st.regs.X10 = dst) (hx11 : st.regs.X11 = aPtr) :
    let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
    CoreIoExec (activeCoreId c) (feSqrTrace c)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = feMulWords a a ∧
        (∀ idx : BitVec 10,
          ¬ (sp'.toNat / 4 ≤ idx.toNat ∧ idx.toNat < sp'.toNat / 4 + 16) →
          ¬ (dst.toNat / 4 ≤ idx.toNat ∧ idx.toNat < dst.toNat / 4 + 8) →
          m.readWord idx = im.readWord idx) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp ∧ s.regs.X10 = dst) := by
  have hpcMul : BitVec.ofNat 32 (sqrBase c) + 2#32 = BitVec.ofNat 32 (mulBase c) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hMv := coreIoExec_of_slBlock c (sqrBase c) 1 _ st im [] (dec_feSqr c)
    hload hnt hnp hpc (by dsimp only [SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini] at hMv
  have hTrSqr : feSqrTrace c = [(BitVec.ofNat 32 (sqrBase c), .pure)] ++ feMulMemTrace c := by
    dsimp only [feSqrTrace]
    rw [List.singleton_append]
  rw [hTrSqr]
  refine hMv.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1r : s1.pc = BitVec.ofNat 32 (mulBase c) ∧ s1.regs.X1 = retPc ∧ s1.regs.X2 = sp ∧
      s1.regs.X10 = dst ∧ s1.regs.X11 = aPtr ∧ s1.regs.X12 = aPtr := by
    rw [hs1]
    dsimp only [evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set]
    rw [hpc, hpcMul, hx1, hx2, hx10, hx11, BitVec.zero_add]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact feMul_exec c s1 im sp dst aPtr aPtr retPc a a haLen haLen hsp hdst hdstDisj
    haRange haNe0 haDisj haRange haDisj haRd haRd hretEven hld1 hnt1 hnp1
    hs1r.1 hs1r.2.1 hs1r.2.2.1 hs1r.2.2.2.1 hs1r.2.2.2.2.1 hs1r.2.2.2.2.2

/-- Full parametric `CoreIoExec` spec for `fe_mul_a_fifo` across ALL 3 cores `c : Fin 3`. -/
theorem feMulFifo_exec (c : Fin 3) (st : BioCoreState) (im : Imem)
    (sp dst bPtr retPc : BitVec 32) (a b : List (BitVec 32))
    (haLen : a.length = 8) (hbLen : b.length = 8)
    (hsp : coreStackBase c + 64 ≤ sp.toNat ∧ sp.toNat % 4 = 0 ∧ sp.toNat ≤ 0x1000)
    (hdst : isCoreStackRange c dst 8)
    (hdstDisj : rangesDisjoint (sp + (-64 : Int64).toBitVec.setWidth 32) 64 dst 32)
    (hbRange : isLocalWordRange bPtr 8)
    (hbDisj : rangesDisjoint bPtr 32 (sp + (-64 : Int64).toBitVec.setWidth 32) 64)
    (hbRd : readWords im bPtr 8 = b)
    (hretEven : retPc.toNat % 2 = 0)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 (mulFifoBase c))
    (hx1 : st.regs.X1 = retPc) (hx2 : st.regs.X2 = sp)
    (hx10 : st.regs.X10 = dst) (hx12 : st.regs.X12 = bPtr) :
    let sp' := sp + (-64 : Int64).toBitVec.setWidth 32
    CoreIoExec (activeCoreId c) (feMulFifoTrace c a)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        readWords m dst 8 = feMulWords a b ∧
        (∀ idx : BitVec 10,
          ¬ (sp'.toNat / 4 ≤ idx.toNat ∧ idx.toNat < sp'.toNat / 4 + 16) →
          ¬ (dst.toNat / 4 ≤ idx.toNat ∧ idx.toNat < dst.toNat / 4 + 8) →
          m.readWord idx = im.readWord idx) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = retPc ∧ s.regs.X2 = sp ∧ s.regs.X10 = dst) := by
  have hpc320 : BitVec.ofNat 32 (mulBase c + 0x31e) + 2#32 = BitVec.ofNat 32 (mulBase c + 0x320) :=
    by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hJTgt :
    (BitVec.ofNat 32 (mulBase c + 0x320) + (-800 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (mulBase c) := by
    rcases fin3_eq c with rfl | rfl | rfl <;> decide
  have hLi := coreIoExec_of_slBlock c (mulBase c + 0x31e) 1 _ st im [] (dec_feMulFifoLi c)
    hload hnt hnp hpc
      (by dsimp only [shiftOps, List.map, SLBlockPre, MiniPre, execMini]; exact ⟨trivial, trivial⟩)
  dsimp only [shiftOps, List.map, evalSLBlock, execMini] at hLi
  have hTr : feMulFifoTrace c a =
      [(BitVec.ofNat 32 (mulFifoBase c), .pure)] ++
      ([(BitVec.ofNat 32 (mulBase c + 0x320), .pure)] ++ mulCoreTrace c true a) := by
    simp only [feMulFifoTrace, mulFifoBase, mulCoreTrace, mulLoadTrace, mulPass1MidTrace,
      mulPass2ExitTrace, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  rw [hTr]
  refine hLi.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst m1
  have hs1Pc : s1.pc = BitVec.ofNat 32 (mulBase c + 0x320) := by
    rw [hs1]
    dsimp only
    rw [hpc, mulFifoBase, hpc320]
  have hJ := coreIoExec_jal c (mulBase c + 0x320) .x0 (-800) 2 _ _ s1 im
    (chk_mulJFifoEntry c) rfl hJTgt hld1 hnt1 hnp1 hs1Pc
  refine hJ.bind fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst m2
  have hs2r : s2.pc = BitVec.ofNat 32 (mulBase c) ∧ s2.regs.X1 = retPc ∧ s2.regs.X2 = sp ∧
      s2.regs.X10 = dst ∧ s2.regs.X11 = 0#32 ∧ s2.regs.X12 = bPtr := by
    rw [hs2, hs1]; dsimp only [evalImmOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
      BioRegs.get, BioRegs.set]
    rw [hx1, hx2, hx10, hx12]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact feMulCore_exec c s2 im sp dst 0#32 bPtr retPc true a b haLen hbLen
    hsp hdst hdstDisj hbRange hbDisj rfl hbRd hretEven
    hld2 hnt2 hnp2 hs2r.1 hs2r.2.1 hs2r.2.2.1 hs2r.2.2.2.1 hs2r.2.2.2.2.1 hs2r.2.2.2.2.2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
