/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyPrehashedProof

/-!
# Tail-Half Verification of `VerifyingKey::verify_strict` (`0x6001_3862..0x6001_38cc`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyStrictBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` machine-code proof of the stack helpers, shared reject/accept epilogue
(`0x6001_388c..0x6001_38a0`), and post-decompress pipeline (`0x6001_3862..0x6001_38cc`) of
`VerifyingKey::verify_strict`:
- ZERO-ASSUMPTION `bao1xBoot0_memcpy_aligned_correct` (`160` B = `40` words, `R_ext` copy),
- ZERO-ASSUMPTION `bao1xBoot0_ed_is_small_order_correct` on `R` (`spF + 76`) and `A` (`vkPtr + 32`),
- `VerifyingKey::verify_raw` (`prehashed = false`),
- ZERO-ASSUMPTION `bao1xBoot0_memcmp_correct` (`32` B) + `SLTU` + `JAL` epilogue!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Private Certified Traces & Symbolic Execution Helpers -/

private abbrev StTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_st_c3 : StTrace := [
  (0x60013862#32, 2, .ADDI .a1 .sp (.int64 240)), (0x60013864#32, 2, .ADDI .a0 .sp (.int64 76)),
  (0x60013866#32, 4, .ADDI .a2 .x0 (.int64 160)), (0x6001386a#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x6001386e#32, 4, .JALR .ra .ra (.int64 1418))]
private noncomputable def tr_st_c4 : StTrace := [
  (0x60013872#32, 2, .ADDI .a0 .sp (.int64 76)), (0x60013874#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60013878#32, 4, .JALR .ra .ra (.int64 612))]
private noncomputable def tr_st_c5 : StTrace := [
  (0x6001387e#32, 4, .ADDI .a0 .s0 (.int64 32)), (0x60013882#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60013886#32, 4, .JALR .ra .ra (.int64 598))]
private noncomputable def tr_st_rej : StTrace := [(0x6001388c#32, 2, .ADDI .a0 .x0 (.int64 1))]
private noncomputable def tr_st_epi : StTrace := [
  (0x6001388e#32, 4, .LW .ra ⟨.sp, (.int64 412)⟩), (0x60013892#32, 4, .LW .s0 ⟨.sp, (.int64 408)⟩),
  (0x60013896#32, 4, .LW .s1 ⟨.sp, (.int64 404)⟩), (0x6001389a#32, 4, .LW .s2 ⟨.sp, (.int64 400)⟩),
  (0x6001389e#32, 2, .ADDI .sp .sp (.int64 416))]
private noncomputable def tr_st_c6 : StTrace := [
  (0x600138a2#32, 2, .ADDI .a0 .sp (.int64 236)), (0x600138a4#32, 2, .ADDI .a2 .sp (.int64 12)),
  (0x600138a6#32, 2, .ADD .a1 .x0 .s0), (0x600138a8#32, 2, .ADDI .a3 .x0 (.int64 0)),
  (0x600138aa#32, 2, .ADD .a4 .x0 .s1), (0x600138ac#32, 2, .ADD .a5 .x0 .s2),
  (0x600138ae#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x600138b2#32, 4, .JALR .ra .ra (.int64 1104))]
private noncomputable def tr_st_c7 : StTrace := [
  (0x600138b6#32, 2, .ADDI .a0 .sp (.int64 236)), (0x600138b8#32, 2, .ADDI .a1 .sp (.int64 12)),
  (0x600138ba#32, 4, .ADDI .a2 .x0 (.int64 32)), (0x600138be#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x600138c2#32, 4, .JALR .ra .ra (.int64 1302))]
private noncomputable def tr_st_sltu : StTrace := [
  (0x600138c6#32, 4, .SLTU .a0 .x0 .a0), (0x600138ca#32, 2, .JAL .x0 (.int64 (-60)))]

private theorem chk_st_tail :
    boot0CheckTrace tr_st_c3 ∧ boot0CheckTrace tr_st_c4 ∧ boot0CheckTrace tr_st_c5 ∧
    boot0CheckTrace tr_st_rej ∧ boot0CheckTrace tr_st_epi ∧ boot0CheckTrace tr_st_c6 ∧
    boot0CheckTrace tr_st_c7 ∧ boot0CheckTrace tr_st_sltu ∧
    boot0FetchDecode 0x6001387c#32 = some (2, ⟨.BNE .a0 .x0 (.int64 16)⟩) ∧
    boot0FetchDecode 0x6001388a#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 24)⟩) ∧
    boot0FetchDecode 0x600138a0#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private def mEmpSt : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩

private theorem emp_matches_st (dmem : Mem 32) : mEmpSt.Matches (fun d => d = dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold mEmpSt CryptoMemV2.asSep CryptoRegionV2.asSep; simp only [Std.ExtHashMap.emp_sep]

private theorem emp_unmatch_st {dmem dmem' : Mem 32}
    (h : mEmpSt.Matches (fun d => d = dmem) dmem') : dmem' = dmem := by
  rcases h with ⟨_, _, _, _, _, _, hS⟩
  unfold mEmpSt CryptoMemV2.asSep CryptoRegionV2.asSep at hS
  simp only [Std.ExtHashMap.emp_sep] at hS; exact hS

private theorem run_st_mem {env : MmioEnv 32} (tr : StTrace) (hChk : boot0CheckTrace tr)
    {pc0 pc1 : BitVec 32} {cr0 : CryptoRegsV2} {m0 m1 : CryptoMemV2} {fr : Mem 32 → Prop}
    {st : MmioState 32} (hPc : st.mach.pc = pc64 pc0) (hAg : cr0.agrees m0 st.mach.data.regs)
    (hM : m0.Matches fr st.mach.data.dmem)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩).map (fun s => (s.pc, s.mem)) = some (pc1, m1)) :
    ∃ (cs' : CryptoSymStateV2) (st' : MmioState 32),
      cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ = some cs' ∧ Boot0Steps env tr.length st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pc1 ∧
      cs'.regs.agrees m1 st'.mach.data.regs ∧ m1.Matches fr st'.mach.data.dmem := by
  cases hT : cryptoSymTraceV2 tr ⟨pc0, cr0, m0⟩ with
  | none => rw [hT] at hRun; cases hRun
  | some cs' =>
    rw [hT] at hRun; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
    obtain ⟨hP, hMe⟩ := hRun
    obtain ⟨st', hB, hL, hPc', hR', hM'⟩ := cryptoSymTraceV2_sound env tr hChk ⟨hPc, hAg, hM⟩ hT
    exact ⟨cs', st', rfl, hB, hL, hP ▸ hPc', hMe ▸ hR', hMe ▸ hM'⟩

private theorem run_st_alu {env : MmioEnv 32} (tr : StTrace) (hChk : boot0CheckTrace tr)
    {pc0 pc1 : BitVec 32} {cr0 : CryptoRegsV2} {st : MmioState 32}
    (hPc : st.mach.pc = pc64 pc0) (hAg : cr0.agrees mEmpSt st.mach.data.regs)
    (hRun : (cryptoSymTraceV2 tr ⟨pc0, cr0, mEmpSt⟩).map (fun s => (s.pc, s.mem)) =
      some (pc1, mEmpSt)) :
    ∃ (cs' : CryptoSymStateV2) (st' : MmioState 32),
      cryptoSymTraceV2 tr ⟨pc0, cr0, mEmpSt⟩ = some cs' ∧ Boot0Steps env tr.length st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 pc1 ∧
      cs'.regs.agrees mEmpSt st'.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  obtain ⟨cs', st', hT, hB, hL, hPc', hR', hM'⟩ :=
    run_st_mem tr hChk hPc hAg (emp_matches_st st.mach.data.dmem) hRun
  exact ⟨cs', st', hT, hB, hL, hPc', hR', emp_unmatch_st hM'⟩

private theorem evSt {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    (h : cr.agrees m rf) (r : Reg) {v : BitVec 32} (hv : (cr.get r).eval = v) :
    rf.get r = v := (h r).1.trans hv

private theorem sep_st_sor (A B C D E F G H I J K L M N : Mem 32 → Prop) :
    (A ⋆ B) ⋆ C ⋆ D ⋆ E ⋆ (F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ M ⋆ N) =
      A ⋆ B ⋆ C ⋆ E ⋆ (F ⋆ G ⋆ D ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ M ⋆ N) := by ac_rfl

private theorem sep_st_soa (A B C D E F G H I J K L M N O : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ (I ⋆ J) ⋆ K ⋆ L ⋆ M ⋆ N ⋆ O) =
      A ⋆ B ⋆ J ⋆ D ⋆ (E ⋆ F ⋆ C ⋆ G ⋆ H ⋆ I ⋆ K ⋆ L ⋆ M ⋆ N ⋆ O) := by ac_rfl

private theorem sep_st_m7 (A B C D E F G H I J K L M N O : Mem 32 → Prop) :
    A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ M ⋆ N ⋆ O) =
      (A ⋆ B) ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ ((J ⋆ C) ⋆ K ⋆ L ⋆ D ⋆ M ⋆ N ⋆ O)) := by ac_rfl

public section

/-! ## 2. Stack Splitting/Gluing & Shared Epilogue Helpers (`verify_strict`) -/

theorem bv32_add_toNat_st {a c : BitVec 32} (h : a.toNat + c.toNat < 2 ^ 32) :
    (a + c).toNat = a.toNat + c.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem valid_off_word_st {p c : BitVec 32} {n m : Nat} {w : Nat → BitVec 32}
    (hAl : p.toNat % 4 = 0) (hc4 : c.toNat % 4 = 0) (hNW : p.toNat + m < 2 ^ 32)
    (hFit : c.toNat + 4 * n ≤ m) : (CryptoRegionV2.word (p + c) n w).Valid :=
  ⟨by rw [bv32_add_toNat_st (by omega)]; omega,
   by rw [bv32_add_toNat_st (by omega)]; omega⟩

theorem add_c_lt_st {p c : BitVec 32} {len m : Nat} (hNW : p.toNat + m < 2 ^ 32)
    (hFit : c.toNat + len ≤ m) : (p + c).toNat + len < 2 ^ 32 := by
  rw [bv32_add_toNat_st (by omega)]; omega

theorem add_c_mod4_st {p c : BitVec 32} {m : Nat} (hAl : p.toNat % 4 = 0)
    (hc4 : c.toNat % 4 = 0) (hNW : p.toNat + m < 2 ^ 32) (hFit : c.toNat ≤ m) :
    (p + c).toNat % 4 = 0 := by
  rw [bv32_add_toNat_st (by omega)]; omega

theorem st_split104 (spF : BitVec 32) (w : Nat → BitVec 32) :
    (CryptoRegionV2.word spF 104 w).asSep =
      (CryptoRegionV2.word spF 3 w).asSep ⋆
      (CryptoRegionV2.byte (spF + 12#32) 64 (wordBytes (fun i => w (3 + i)))).asSep ⋆
      (CryptoRegionV2.word (spF + 76#32) 40 (fun i => w (19 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 236#32) 41 (fun i => w (59 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 400#32) 4 (fun i => w (100 + i))).asSep := by
  rw [wordRegionV2_split_at spF 3 101 w (by decide),
      show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl,
      wordRegionV2_split_at (spF + 12#32) 16 85 (fun i => w (3 + i)) (by decide),
      show (spF + 12#32) + BitVec.ofNat 32 (4 * 16) = spF + 76#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_eq_byteRegionV2 (spF + 12#32) 16 (fun i => w (3 + i)),
      wordRegionV2_congr (spF + 76#32) 85 (fun i => w (3 + (16 + i))) (fun i => w (19 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 76#32) 40 45 (fun i => w (19 + i)) (by decide),
      show (spF + 76#32) + BitVec.ofNat 32 (4 * 40) = spF + 236#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 236#32) 45 (fun i => w (19 + (40 + i))) (fun i => w (59 + i))
        (fun i _ => by congr 1; omega),
      wordRegionV2_split_at (spF + 236#32) 41 4 (fun i => w (59 + i)) (by decide),
      show (spF + 236#32) + BitVec.ofNat 32 (4 * 41) = spF + 400#32 by rw [BitVec.add_assoc]; rfl,
      wordRegionV2_congr (spF + 400#32) 4 (fun i => w (59 + (41 + i))) (fun i => w (100 + i))
        (fun i _ => by congr 1; omega)]
  ac_rfl

theorem st_glue104 (spF : BitVec 32)
    (w0 : Nat → BitVec 32) (bSig : Nat → UInt8) (wR wScr wSv : Nat → BitVec 32) :
    ∃ w : Nat → BitVec 32,
      (CryptoRegionV2.word spF 3 w0).asSep ⋆
      (CryptoRegionV2.byte (spF + 12#32) 64 bSig).asSep ⋆
      (CryptoRegionV2.word (spF + 76#32) 40 wR).asSep ⋆
      (CryptoRegionV2.word (spF + 236#32) 41 wScr).asSep ⋆
      (CryptoRegionV2.word (spF + 400#32) 4 wSv).asSep =
      (CryptoRegionV2.word spF 104 w).asSep := by
  rw [byteRegionV2_eq_wordRegionV2 (spF + 12#32) 16 bSig]
  obtain ⟨u1, h1⟩ := wordRegionV2_glue2 (spF + 236#32) 41 4 wScr wSv (by decide)
  rw [show (spF + 236#32) + BitVec.ofNat 32 (4 * 41) = spF + 400#32 by
      rw [BitVec.add_assoc]; rfl] at h1
  obtain ⟨u2, h2⟩ := wordRegionV2_glue2 (spF + 76#32) 40 45 wR u1 (by decide)
  rw [show (spF + 76#32) + BitVec.ofNat 32 (4 * 40) = spF + 236#32 by
      rw [BitVec.add_assoc]; rfl] at h2
  obtain ⟨u3, h3⟩ := wordRegionV2_glue2 (spF + 12#32) 16 85 (bytesWord bSig) u2 (by decide)
  rw [show (spF + 12#32) + BitVec.ofNat 32 (4 * 16) = spF + 76#32 by
      rw [BitVec.add_assoc]; rfl] at h3
  obtain ⟨u4, h4⟩ := wordRegionV2_glue2 spF 3 101 w0 u3 (by decide)
  rw [show BitVec.ofNat 32 (4 * 3) = 12#32 from rfl] at h4
  refine ⟨u4, ?_⟩
  rw [← h4, ← h3, ← h2, ← h1]; ac_rfl

theorem st_epilogue (env : MmioEnv 32) (st : MmioState 32) (fr : Mem 32 → Prop)
    (spF ra s0Init s1Init s2Init a0Val : BitVec 32) (svW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 0x6001388e#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hA0 : st.mach.data.regs.get .a0 = a0Val)
    (hRaAl : ra.toNat % 2 = 0)
    (hVSv : (CryptoRegionV2.word (spF + 400#32) 4 svW).Valid)
    (hSv0 : svW 0 = s2Init) (hSv1 : svW 1 = s1Init)
    (hSv2 : svW 2 = s0Init) (hSv3 : svW 3 = ra)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 400#32) 4 svW).asSep ⋆ fr) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spF + 416#32 ∧
      st'.mach.data.regs.get .s0 = s0Init ∧ st'.mach.data.regs.get .s1 = s1Init ∧
      st'.mach.data.regs.get .s2 = s2Init ∧ st'.mach.data.regs.get .a0 = a0Val ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 400#32) 4 svW).asSep ⋆ fr) := by
  obtain ⟨_, _, _, _, hcEpi, _, _, _, _, _, hRet⟩ := chk_st_tail
  let m0 : CryptoMemV2 := ⟨.word (spF + 400#32) 4 svW, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 (spF + 400#32) (-400#32)), (.a0, .val a0Val)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ :=
    run_st_mem tr_st_epi hcEpi hPc hAg0 (cryptoMemV2_mk1_matches hVSv hMem) rfl
  have hEq1 := Option.some.inj hT1
  have hRa1 : st1.mach.data.regs.get .ra = ra :=
    (evSt hR1 .ra (v := svW 3) (by rw [← hEq1]; try rfl)).trans hSv3
  obtain ⟨st2, hS2, hL2, hPc2, hR2, hD2⟩ := boot0Step_ret env hPc1 hRa1 hRaAl hRet
  refine ⟨_, st2, hB1.trans (boot0Steps_one hS2), by rw [hL2, hL1], hPc2,
    by rw [hR2, evSt hR1 .sp (v := (spF + 400#32) + ((-400#32) + 416#32))
        (by rw [← hEq1]; try rfl), BitVec.add_assoc]; rfl,
    by rw [hR2]; exact (evSt hR1 .s0 (v := svW 2) (by rw [← hEq1]; try rfl)).trans hSv2,
    by rw [hR2]; exact (evSt hR1 .s1 (v := svW 1) (by rw [← hEq1]; try rfl)).trans hSv1,
    by rw [hR2]; exact (evSt hR1 .s2 (v := svW 0) (by rw [← hEq1]; try rfl)).trans hSv0,
    by rw [hR2]; exact evSt hR1 .a0 (v := a0Val) (by rw [← hEq1]; try rfl),
    by rw [hD2]; exact (cryptoMemV2_mk1_unmatch hM1).2⟩

theorem st_reject (env : MmioEnv 32) (st : MmioState 32) (fr : Mem 32 → Prop)
    (spF ra s0Init s1Init s2Init : BitVec 32) (svW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 0x6001388c#32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hRaAl : ra.toNat % 2 = 0)
    (hVSv : (CryptoRegionV2.word (spF + 400#32) 4 svW).Valid)
    (hSv0 : svW 0 = s2Init) (hSv1 : svW 1 = s1Init)
    (hSv2 : svW 2 = s0Init) (hSv3 : svW 3 = ra)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 400#32) 4 svW).asSep ⋆ fr) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spF + 416#32 ∧
      st'.mach.data.regs.get .s0 = s0Init ∧ st'.mach.data.regs.get .s1 = s1Init ∧
      st'.mach.data.regs.get .s2 = s2Init ∧ st'.mach.data.regs.get .a0 = 1#32 ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word (spF + 400#32) 4 svW).asSep ⋆ fr) := by
  obtain ⟨_, _, _, hcRej, _, _, _, _, _, _, _⟩ := chk_st_tail
  let r0 := mkCryptoRegsV2 st.mach.data.regs [(.sp, .val spF)]
  have hAg0 : r0.agrees mEmpSt st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp, trivial⟩
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hD1⟩ :=
    run_st_alu tr_st_rej hcRej hPc hAg0 (pc1 := 0x6001388e#32) rfl
  have hEq1 := Option.some.inj hT1
  obtain ⟨k2, st2, hB2, hL2, hPc2, hSp2, hS0, hS1, hS2, hA0, hM2⟩ :=
    st_epilogue env st1 fr spF ra s0Init s1Init s2Init 1#32 svW hPc1
      (evSt hR1 .sp (v := spF) (by rw [← hEq1]; try rfl))
      (evSt hR1 .a0 (v := 1#32) (by rw [← hEq1]; try rfl))
      hRaAl hVSv hSv0 hSv1 hSv2 hSv3 (by rw [hD1]; exact hMem)
  exact ⟨_, st2, hB1.trans hB2, by rw [hL2, hL1], hPc2, hSp2, hS0, hS1, hS2, hA0, hM2⟩

/-! ## 3. Post-Decompress Pipeline (`0x6001_3862..0x6001_38cc`) -/

private theorem st_phase3_verify_raw_memcmp (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat) (hCalVR : ow.verifyRaw.stackWords ≤ calWords)
    (stEntry st8 : MmioState 32) (hLPre8 : st8.mmioLog = stEntry.mmioLog)
    (frame : Mem 32 → Prop)
    (spCal vkPtr msgPtr sigPtr ra s0Init s1Init s2Init : BitVec 32)
    (calW7 frmW axW ayW azW atW rPackW scrW0 svW1 : Nat → BitVec 32)
    (pkB sigB : Nat → UInt8) (msg : List UInt8) (A : ExtPoint)
    (hPc8 : st8.mach.pc = pc64 0x600138a2#32)
    (hSp8 : st8.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords))
    (hS0_8 : st8.mach.data.regs.get .s0 = vkPtr)
    (hS1_8 : st8.mach.data.regs.get .s1 = msgPtr)
    (hS2_8 : st8.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length)
    (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 104)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hMsgLen : msg.length < 2 ^ 32) (hMsgWrap : msgPtr.toNat + msg.length < 2 ^ 32)
    (hMsgDisjSt : msg.length = 0 ∨ spCal.toNat + 4 * (calWords + 104) ≤ msgPtr.toNat ∨
      msgPtr.toNat + msg.length ≤ spCal.toNat)
    (hRemAl : 128 ≤ msg.length - 64 → (msgPtr + 64#32).toNat % 4 = 0)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hSLt : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < edL)
    (hSv0 : svW1 0 = s2Init) (hSv1 : svW1 1 = s1Init)
    (hSv2 : svW1 2 = s0Init) (hSv3 : svW1 3 = ra)
    (hLay8 : Bao1xMmioMemLayout st8.mach.data.dmem)
    (hMsg8 : MemReadsBytes st8.mach.data.dmem msgPtr msg)
    (hM8 : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st8.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW7).asSep ⋆
        (CryptoRegionV2.word spF 3 frmW).asSep ⋆
        (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆
        (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
        (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆
        (CryptoRegionV2.word (spF + 400#32) 4 svW1).asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    ∃ (k : Nat) (stF : MmioState 32) (calW' frmW' : Nat → BitVec 32) (rCalcB : Nat → UInt8),
      Boot0Steps env k st8 stF ∧
      (∃ pfx, stF.mmioLog = pfx ++ stEntry.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) ∧
      stF.mach.pc = pc64 ra ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)) ∧
      stF.mach.data.regs.get .s0 = s0Init ∧ stF.mach.data.regs.get .s1 = s1Init ∧
      stF.mach.data.regs.get .s2 = s2Init ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104 frmW').asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ∨ stF.mach.data.regs.get .a0 = 1#32) ∧
      (StrictMmioConsistent stEntry stF (rL ++ pkL ++ msg) →
        VerifyRawRCalcSpec false pkL rL sL msg A ((List.range 32).map rCalcB)) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ↔ (List.range 32).map rCalcB = rL) := by
  intro pkL rL sL
  obtain ⟨_, _, _, _, _, hcC6, hcC7, hcSltu, _, _, _⟩ := chk_st_tail
  have hSpTotNW : spCal.toNat + 4 * (calWords + 104) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hSpSram.2 sram_top_lt_pow32_ow
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpFTo : spF.toNat = spCal.toNat + 4 * calWords := bv32_add_ofNat_toNat_ow (by omega)
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSram : InSramSpan spF 416 := inSramSpan_sub hSpSram (by omega)
  have hSpFNW : spF.toNat + 416 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 sram_top_lt_pow32_ow
  have hSp0Eq : spCal + BitVec.ofNat 32 (4 * (calWords + 104)) = spF + 416#32 := by
    dsimp only [spF]
    rw [BitVec.add_assoc, show (416#32 : BitVec 32) = BitVec.ofNat 32 416 from rfl,
        ← BitVec.ofNat_add, show 4 * (calWords + 104) = 4 * calWords + 416 by omega]
  have hVSv1 : (CryptoRegionV2.word (spF + 400#32) 4 svW1).Valid :=
    valid_off_word_st hSpFAl (by decide) hSpFNW (by decide)
  let pSig := (CryptoRegionV2.byte sigPtr 64 sigB).asSep
  let pRoL := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let pRoOne := (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep
  let pRoD := (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep
  let pRoI := (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep
  let pRest := VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSig ⋆ pRoL ⋆ pRoOne ⋆
    pRoD ⋆ pRoI ⋆ frame
  let pPad0 := (CryptoRegionV2.word spF 3 frmW).asSep
  let pSigCopy := (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep
  let pSv1 := (CryptoRegionV2.word (spF + 400#32) 4 svW1).asSep
  let r8 := mkCryptoRegsV2 st8.mach.data.regs
    [(.sp, .val spF), (.s0, .val vkPtr), (.s1, .val msgPtr),
     (.s2, .val (BitVec.ofNat 32 msg.length))]
  have hAg8 : r8.agrees mEmpSt st8.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp8, trivial⟩
    · exact ⟨by simp, hS0_8, trivial⟩
    · exact ⟨by simp, hS1_8, trivial⟩
    · exact ⟨by simp, hS2_8, trivial⟩
  obtain ⟨cs9, st9, hT9, hB9, hL9, hPc9, hR9, hD9⟩ :=
    run_st_alu tr_st_c6 hcC6 hPc8 hAg8 (pc1 := PC_VERIFY_RAW) rfl
  have hEq9 := Option.some.inj hT9
  have hVCal7 : (CryptoRegionV2.word spCal calWords calW7).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiVR, hSpVR, hCalSpVR⟩ :=
    carve_top_stack ow.verifyRaw.hStackPos (calW := calW7) hCalVR hVCal7
  let spVR := spCal + BitVec.ofNat 32 (4 * (calWords - ow.verifyRaw.stackWords))
  let pScrHi33 := (CryptoRegionV2.word (spF + 268#32) 33 (fun i => scrW0 (8 + i))).asSep
  let frVR := (CryptoRegionV2.word spCal (calWords - ow.verifyRaw.stackWords) calW7).asSep ⋆
    pPad0 ⋆ (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆ pScrHi33 ⋆ pSv1 ⋆
    pSig ⋆ pRoL ⋆ pRoOne ⋆ pRoD ⋆ pRoI ⋆ frame
  have hMVR : st9.mach.data.dmem =⋆
      (CryptoRegionV2.word spVR ow.verifyRaw.stackWords
        (fun i => calW7 (calWords - ow.verifyRaw.stackWords + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 236#32) 8 scrW0).asSep ⋆
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSigCopy ⋆ frVR := by
    rw [hD9]; dsimp only at hM8
    rw [hCalSpVR, wordRegionV2_split_at (spF + 236#32) 8 33 scrW0 (by decide),
        show (spF + 236#32) + BitVec.ofNat 32 (4 * 8) = spF + 268#32 by
          rw [BitVec.add_assoc]; rfl] at hM8
    exact sep_ac (by
      dsimp only [frVR, spVR, pPad0, pSigCopy, pScrHi33, pSv1, pSig, pRoL, pRoOne,
        pRoD, pRoI, spF]; ac_rfl) hM8
  obtain ⟨_, st10, pfxVRd, pfxVWr, _, vrW', rCalcB, hBVR, hLVR, hVRdEq, hVWrRds, hVWrOpt2, hPc10,
      hSp10, _, _, hM10, hRCalcSpec⟩ :=
    ow.verifyRaw.run st9 frVR spVR (spF + 236#32) vkPtr (spF + 12#32) msgPtr 0x600138b6#32
      false (fun i => calW7 (calWords - ow.verifyRaw.stackWords + i))
      scrW0 axW ayW azW atW pkB sigB msg A (by rw [hD9]; exact hLay8) (by rw [hD9]; exact hMsg8)
      hPc9 ((evSt hR9 .sp (v := spF) (by rw [← hEq9]; try rfl)).trans hSpVR.symm)
      (evSt hR9 .a0 (v := spF + 236#32) (by rw [← hEq9]; try rfl))
      ((evSt hR9 .a1 (v := 0#32 + vkPtr) (by rw [← hEq9]; try rfl)).trans (BitVec.zero_add _))
      (evSt hR9 .a2 (v := spF + 12#32) (by rw [← hEq9]; try rfl))
      (evSt hR9 .a3 (v := 0#32) (by rw [← hEq9]; try rfl))
      ((evSt hR9 .a4 (v := 0#32 + msgPtr) (by rw [← hEq9]; try rfl)).trans (BitVec.zero_add _))
      ((evSt hR9 .a5 (v := 0#32 + BitVec.ofNat 32 msg.length)
        (by rw [← hEq9]; try rfl)).trans (BitVec.zero_add _))
      (evSt hR9 .ra (v := 0x600138b6#32) (by rw [← hEq9]; try rfl)) (by decide)
      hVHiVR.1 (inSramSpan_sub hSpSram (by omega))
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (inSramSpan_sub hSpFSram (by omega))
      hVkAl hVkWrap hVkDom
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (inSramSpan_sub hSpFSram (by omega))
      hMsgLen hMsgWrap
      (by have h1 : spVR.toNat = spCal.toNat + 4 * (calWords - ow.verifyRaw.stackWords) :=
            bv32_add_ofNat_toNat_ow (by omega)
          rcases hMsgDisjSt with h0 | hL | hR
          · exact Or.inl h0
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega)))
      hRemAl hBX hBY hBZ hBT hAX hAY hAZ hAT hSLt hMVR
  let calW10 : Nat → BitVec 32 := fun i =>
    if i < calWords - ow.verifyRaw.stackWords then calW7 i
    else vrW' (i - (calWords - ow.verifyRaw.stackWords))
  have hCalG10 := glue_top_stack (spCal := spCal) (N := calWords)
    (k := ow.verifyRaw.stackWords) calW7 vrW' hCalVR (by omega)
  have hSp10' : st10.mach.data.regs.get .sp = spF := hSp10.trans hSpVR
  let r10 := mkCryptoRegsV2 st10.mach.data.regs [(.sp, .val spF)]
  have hAg10 : r10.agrees mEmpSt st10.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp10', trivial⟩
  obtain ⟨cs11, st11, hT11, hB11, hL11, hPc11, hR11, hD11⟩ :=
    run_st_alu tr_st_c7 hcC7 hPc10 hAg10 (pc1 := PC_MEMCMP) rfl
  have hEq11 := Option.some.inj hT11
  let frCmp := (CryptoRegionV2.word spCal calWords calW10).asSep ⋆
    pPad0 ⋆ (CryptoRegionV2.byte (spF + 44#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆ pScrHi33 ⋆ pSv1 ⋆ pRest
  have hMCmp : st11.mach.data.dmem =⋆
      (CryptoRegionV2.byte (spF + 236#32) 32 rCalcB).asSep ⋆
      (CryptoRegionV2.byte (spF + 12#32) 32 sigB).asSep ⋆ frCmp := by
    rw [hD11]
    rw [byteRegionV2_split_at (spF + 12#32) 32 32 sigB (by decide),
        show (spF + 12#32) + BitVec.ofNat 32 32 = spF + 44#32 by rw [BitVec.add_assoc]; rfl] at hM10
    have hM10' : st10.mach.data.dmem =⋆
        (CryptoRegionV2.byte (spF + 236#32) 32 rCalcB).asSep ⋆
        (CryptoRegionV2.byte (spF + 12#32) 32 sigB).asSep ⋆
        ((CryptoRegionV2.word spCal (calWords - ow.verifyRaw.stackWords) calW7).asSep ⋆
         (CryptoRegionV2.word spVR ow.verifyRaw.stackWords vrW').asSep) ⋆
        (pPad0 ⋆ (CryptoRegionV2.byte (spF + 44#32) 32 (fun i => sigB (32 + i))).asSep ⋆
         (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆ pScrHi33 ⋆ pSv1 ⋆ pRest) :=
      sep_ac (by dsimp only [frVR, pRest]; ac_rfl) hM10
    rw [hCalG10] at hM10'; exact sep_ac (by dsimp only [frCmp]; ac_rfl) hM10'
  obtain ⟨_, st12, hBCmp, hLCmp, hPc12, hSp12, hM12, hCmpIff⟩ :=
    stepMemcmp32_v2 env st11 frCmp (spF + 236#32) (spF + 12#32) 0x600138c6#32 rCalcB sigB
      hPc11 (evSt hR11 .a0 (v := spF + 236#32) (by rw [← hEq11]; try rfl))
      (evSt hR11 .a1 (v := spF + 12#32) (by rw [← hEq11]; try rfl))
      (evSt hR11 .a2 (v := 32#32) (by rw [← hEq11]; try rfl))
      (evSt hR11 .ra (v := 0x600138c6#32) (by rw [← hEq11]; try rfl)) (by decide)
      (Nat.le_of_lt (add_c_lt_st hSpFNW (by decide)))
      (Nat.le_of_lt (add_c_lt_st hSpFNW (by decide))) hMCmp
  let cmpRes := st12.mach.data.regs.get .a0
  have hSp12' : st12.mach.data.regs.get .sp = spF :=
    hSp12.trans (evSt hR11 .sp (v := spF) (by rw [← hEq11]; try rfl))
  let r12 := mkCryptoRegsV2 st12.mach.data.regs [(.sp, .val spF), (.a0, .val cmpRes)]
  have hAg12 : r12.agrees mEmpSt st12.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hSp12', trivial⟩
    · exact ⟨by simp, rfl, trivial⟩
  obtain ⟨cs13, st13, hT13, hB13, hL13, hPc13, hR13, hD13⟩ :=
    run_st_alu tr_st_sltu hcSltu hPc12 hAg12 (pc1 := 0x6001388e#32) rfl
  have hEq13 := Option.some.inj hT13
  let a0Out := if (0#32 : BitVec 32).ult cmpRes then 1#32 else 0#32
  let frEpi := (CryptoRegionV2.word spCal calWords calW10).asSep ⋆
    pPad0 ⋆ (CryptoRegionV2.byte (spF + 12#32) 32 sigB).asSep ⋆
    (CryptoRegionV2.byte (spF + 44#32) 32 (fun i => sigB (32 + i))).asSep ⋆
    (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
    (CryptoRegionV2.byte (spF + 236#32) 32 rCalcB).asSep ⋆ pScrHi33 ⋆ pRest
  obtain ⟨_, stF, hBEpi, hLEpi, hPcF, hSpF', hS0F, hS1F, hS2F, hA0F, hMF⟩ :=
    st_epilogue env st13 frEpi spF ra s0Init s1Init s2Init a0Out svW1 hPc13
      (evSt hR13 .sp (v := spF) (by rw [← hEq13]; try rfl))
      (evSt hR13 .a0 (v := a0Out) (by rw [← hEq13]; try rfl))
      hRaAl hVSv1 hSv0 hSv1 hSv2 hSv3
      (by rw [hD13]; exact sep_ac (by dsimp only [frCmp, frEpi, pSv1]; ac_rfl) hM12)
  obtain ⟨scrWF, hScrGF⟩ := wordRegionV2_glue2 (spF + 236#32) 8 33
    (bytesWord rCalcB) (fun i => scrW0 (8 + i)) (by decide)
  rw [show (spF + 236#32) + BitVec.ofNat 32 (4 * 8) = spF + 268#32 by
      rw [BitVec.add_assoc]; rfl] at hScrGF
  obtain ⟨frmWF, hFrmGF⟩ := st_glue104 spF frmW sigB rPackW scrWF svW1
  have hA0Iff : stF.mach.data.regs.get .a0 = 0#32 ↔ (List.range 32).map rCalcB = rL := by
    rw [hA0F, bv32_sltu_zero_eq_zero_iff, hCmpIff, list_range_map_eq_iff]
  have hLogAll : stF.mmioLog = (pfxVRd ++ pfxVWr) ++ stEntry.mmioLog := by
    rw [hLEpi, hL13, hLCmp, hL11, hLVR, hL9, hLPre8]
  have hSpecOfCh : StrictMmioConsistent stEntry stF (rL ++ pkL ++ msg) →
      VerifyRawRCalcSpec false pkL rL sL msg A ((List.range 32).map rCalcB) := by
    rintro ⟨pfxChal, hChLog, hMatch⟩
    have hPfxEq : pfxVRd ++ pfxVWr = pfxChal := list_cancel_right_ow (hLogAll.symm.trans hChLog)
    rw [← hPfxEq] at hMatch
    exact hRCalcSpec (by simpa [List.nil_append] using hMatch)
  have hRdsAll : ∃ pfx, stF.mmioLog = pfx ++ stEntry.mmioLog ∧
      (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16)) := by
    refine ⟨pfxVRd ++ pfxVWr, hLogAll, Or.inr ⟨?_, ?_⟩⟩
    · rw [countOpt2Ifstart_append, hVRdEq, countOpt2Ifstart_vRd, hVWrOpt2]
    · rw [countDigestReads_append, hVRdEq, countDigestReads_vRd,
          countDigestReads_eq_zero_of_sfr hVWrRds]
  refine ⟨_, stF, calW10, frmWF, rCalcB,
    ((hB9.trans hBVR).trans hB11).trans ((hBCmp.trans hB13).trans hBEpi),
    hRdsAll, hPcF, hSpF'.trans hSp0Eq.symm, hS0F, hS1F, hS2F, ?_,
    by rw [hA0F]; exact bv32_sltu_zero_cases cmpRes, hSpecOfCh, hA0Iff⟩
  dsimp only [frEpi] at hMF
  rw [byteRegionV2_eq_wordRegionV2 (spF + 236#32) 8 rCalcB] at hMF
  have hSigG : (CryptoRegionV2.byte (spF + 12#32) 32 sigB).asSep ⋆
      (CryptoRegionV2.byte (spF + 44#32) 32 (fun i => sigB (32 + i))).asSep = pSigCopy := by
    dsimp only [pSigCopy]
    rw [byteRegionV2_split_at (spF + 12#32) 32 32 sigB (by decide),
        show (spF + 12#32) + BitVec.ofNat 32 32 = spF + 44#32 by rw [BitVec.add_assoc]; rfl]
  have hMF' : stF.mach.data.dmem =⋆
      (CryptoRegionV2.word spCal calWords calW10).asSep ⋆
      (pPad0 ⋆ ((CryptoRegionV2.byte (spF + 12#32) 32 sigB).asSep ⋆
        (CryptoRegionV2.byte (spF + 44#32) 32 (fun i => sigB (32 + i))).asSep) ⋆
       (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
       ((CryptoRegionV2.word (spF + 236#32) 8 (bytesWord rCalcB)).asSep ⋆ pScrHi33) ⋆
       pSv1) ⋆ pRest :=
    sep_ac (by dsimp only [pSv1]; ac_rfl) hMF
  rw [hSigG, hScrGF, hFrmGF] at hMF'
  exact sep_ac (by dsimp only [pRest, pSig, pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hMF'

/-- Exact machine-code proof of `verify_strict` from `0x6001_3862` (right after `decompress`
accepted `R`) through `memcpy160`, `is_small_order(R)`, `is_small_order(A)`,
`verify_raw(prehashed = false)`, `memcmp(32)`, `SLTU`, and epilogue. -/
theorem st_phase2_smallOrder_and_raw (env : MmioEnv 32) (ow : OuterWrapperContracts env)
    (calWords : Nat)
    (hCal : 612 ≤ calWords ∧ ow.verifyRaw.stackWords ≤ calWords)
    (stEntry st0 : MmioState 32) (hLPre0 : st0.mmioLog = stEntry.mmioLog)
    (frame : Mem 32 → Prop)
    (spCal vkPtr msgPtr sigPtr ra s0Init s1Init s2Init : BitVec 32)
    (calW frmW axW ayW azW atW rxW ryW rzW rtW svW1 : Nat → BitVec 32)
    (pkB sigB : Nat → UInt8) (msg : List UInt8) (A R : ExtPoint)
    (hPc0 : st0.mach.pc = pc64 0x60013862#32)
    (hSp0 : st0.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * calWords))
    (hS0_0 : st0.mach.data.regs.get .s0 = vkPtr)
    (hS1_0 : st0.mach.data.regs.get .s1 = msgPtr)
    (hS2_0 : st0.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length)
    (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spCal.toNat % 4 = 0) (hSpSram : InSramSpan spCal (4 * (calWords + 104)))
    (hVkAl : vkPtr.toNat % 4 = 0) (hVkWrap : vkPtr.toNat + 192 < 2 ^ 32)
    (hVkDom : vkPtr.toNat + 192 ≤ (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat ∨
      (BOOT0_START + BitVec.ofNat 32 RODATA_ED25519PH_DOM_OFF).toNat + 32 ≤ vkPtr.toNat)
    (hMsgLen : msg.length < 2 ^ 32) (hMsgWrap : msgPtr.toNat + msg.length < 2 ^ 32)
    (hRemAl : 128 ≤ msg.length - 64 → (msgPtr + 64#32).toNat % 4 = 0)
    (hBX : Fe2625Bnd (2 ^ 26) axW) (hBY : Fe2625Bnd (2 ^ 26) ayW)
    (hBZ : Fe2625Bnd (2 ^ 26) azW) (hBT : Fe2625Bnd (2 ^ 26) atW)
    (hAX : feVal axW % p25519 = A.X % p25519) (hAY : feVal ayW % p25519 = A.Y % p25519)
    (hAZ : feVal azW % p25519 = A.Z % p25519) (hAT : feVal atW % p25519 = A.T % p25519)
    (hBRX : Fe2625Bnd (2 ^ 26) rxW) (hBRY : Fe2625Bnd (2 ^ 26) ryW)
    (hBRZ : Fe2625Bnd (2 ^ 26) rzW)
    (hRX : feVal rxW % p25519 = R.X % p25519) (hRY : feVal ryW % p25519 = R.Y % p25519)
    (hRZ : feVal rzW % p25519 = R.Z % p25519)
    (hSLt : leBytesToNat ((List.range 32).map (fun i => sigB (32 + i))) < edL)
    (hSv0 : svW1 0 = s2Init) (hSv1 : svW1 1 = s1Init)
    (hSv2 : svW1 2 = s0Init) (hSv3 : svW1 3 = ra)
    (hLayF : LayoutPreservingFrame spCal (calWords + 104)
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hMsgF : MsgPreservingFrame spCal (calWords + 104) msgPtr msg
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
       (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
       (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
       (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame))
    (hM0 : let spF := spCal + BitVec.ofNat 32 (4 * calWords)
      st0.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW).asSep ⋆
        (CryptoRegionV2.word spF 3 frmW).asSep ⋆
        (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep ⋆
        (CryptoRegionV2.word (spF + 76#32) 40 (fun i => frmW (19 + i))).asSep ⋆
        (CryptoRegionV2.word (spF + 236#32) 1 (fun _ => 1#32)).asSep ⋆
        ExtPointRegion (spF + 240#32) rxW ryW rzW rtW ⋆
        (CryptoRegionV2.word (spF + 400#32) 4 svW1).asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) :
    let pkL : List UInt8 := (List.range 32).map pkB
    let rL : List UInt8 := (List.range 32).map sigB
    let sL : List UInt8 := (List.range 32).map (fun i => sigB (32 + i))
    ∃ (k : Nat) (stF : MmioState 32) (calW' frmW' : Nat → BitVec 32),
      Boot0Steps env k st0 stF ∧
      (∃ pfx, stF.mmioLog = pfx ++ stEntry.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16))) ∧
      stF.mach.pc = pc64 ra ∧
      stF.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 (4 * (calWords + 104)) ∧
      stF.mach.data.regs.get .s0 = s0Init ∧ stF.mach.data.regs.get .s1 = s1Init ∧
      stF.mach.data.regs.get .s2 = s2Init ∧
      (stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW').asSep ⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * calWords)) 104 frmW').asSep ⋆
        VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
        (CryptoRegionV2.byte sigPtr 64 sigB).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) ∧
      (stF.mach.data.regs.get .a0 = 0#32 ∨ stF.mach.data.regs.get .a0 = 1#32) ∧
      (StrictMmioConsistent stEntry stF (rL ++ pkL ++ msg) →
        stF.mach.data.regs.get .a0 = 0#32 →
        ¬edIsSmallOrder R ∧ ¬edIsSmallOrder A ∧
        VerifyRawRCalcSpec false pkL rL sL msg A rL) ∧
      (StrictMmioConsistent stEntry stF (rL ++ pkL ++ msg) →
        ¬edIsSmallOrder R → ¬edIsSmallOrder A → ∃ rCalcB : Nat → UInt8,
        VerifyRawRCalcSpec false pkL rL sL msg A ((List.range 32).map rCalcB) ∧
        (stF.mach.data.regs.get .a0 = 0#32 ↔ (List.range 32).map rCalcB = rL)) := by
  intro pkL rL sL
  obtain ⟨hcC3, hcC4, hcC5, _, _, hcC6, hcC7, hcSltu, hBr387c, hBr388a, _⟩ := chk_st_tail
  have hSpTotNW : spCal.toNat + 4 * (calWords + 104) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hSpSram.2 sram_top_lt_pow32_ow
  let spF : BitVec 32 := spCal + BitVec.ofNat 32 (4 * calWords)
  have hSpFTo : spF.toNat = spCal.toNat + 4 * calWords := bv32_add_ofNat_toNat_ow (by omega)
  have hSpFAl : spF.toNat % 4 = 0 := by rw [hSpFTo]; omega
  have hSpFSram : InSramSpan spF 416 := inSramSpan_sub hSpSram (by omega)
  have hSpFNW : spF.toNat + 416 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 sram_top_lt_pow32_ow
  have hSp0Eq : spCal + BitVec.ofNat 32 (4 * (calWords + 104)) = spF + 416#32 := by
    dsimp only [spF]
    rw [BitVec.add_assoc, show (416#32 : BitVec 32) = BitVec.ofNat 32 416 from rfl,
        ← BitVec.ofNat_add, show 4 * (calWords + 104) = 4 * calWords + 416 by omega]
  have hVSv1 : (CryptoRegionV2.word (spF + 400#32) 4 svW1).Valid :=
    valid_off_word_st hSpFAl (by decide) hSpFNW (by decide)
  let pSig := (CryptoRegionV2.byte sigPtr 64 sigB).asSep
  let pRoL := (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep
  let pRoOne := (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep
  let pRoD := (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep
  let pRoI := (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep
  let pRest := VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSig ⋆ pRoL ⋆ pRoOne ⋆
    pRoD ⋆ pRoI ⋆ frame
  let pPad0 := (CryptoRegionV2.word spF 3 frmW).asSep
  let pSigCopy := (CryptoRegionV2.byte (spF + 12#32) 64 sigB).asSep
  let pTag1 := (CryptoRegionV2.word (spF + 236#32) 1 (fun _ => 1#32)).asSep
  let pSv1 := (CryptoRegionV2.word (spF + 400#32) 4 svW1).asSep
  let rPackW := extPack40 rxW ryW rzW rtW
  obtain ⟨scrW0, hScrG0⟩ := wordRegionV2_glue2 (spF + 236#32) 1 40 (fun _ => 1#32) rPackW
    (by decide)
  rw [show (spF + 236#32) + BitVec.ofNat 32 (4 * 1) = spF + 240#32 by
      rw [BitVec.add_assoc]; rfl] at hScrG0
  -- 1. Setup + ZERO-ASSUMPTION `memcpy(spF + 76, spF + 240, 160)` (40w)
  let r0 := mkCryptoRegsV2 st0.mach.data.regs [(.sp, .val spF)]
  have hAg0 : r0.agrees mEmpSt st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp0, trivial⟩
  obtain ⟨cs1, st1, hT1, hB1, hL1, hPc1, hR1, hD1⟩ :=
    run_st_alu tr_st_c3 hcC3 hPc0 hAg0 (pc1 := PC_MEMCPY) rfl
  have hEq1 := Option.some.inj hT1
  have hVCal0 : (CryptoRegionV2.word spCal calWords calW).Valid := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiM, hSpM, hCalM⟩ :=
    carve_top_stack (by decide : 0 < 4) (calW := calW) (by omega) hVCal0
  let spM := spCal + BitVec.ofNat 32 (4 * (calWords - 4))
  let frM := (CryptoRegionV2.word spCal (calWords - 4) calW).asSep ⋆
    pPad0 ⋆ pSigCopy ⋆ pTag1 ⋆ pSv1 ⋆ pRest
  have hMM : st1.mach.data.dmem =⋆
      (CryptoRegionV2.word spM 4 (fun i => calW (calWords - 4 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 76#32) 40 (fun i => frmW (19 + i))).asSep ⋆
      (CryptoRegionV2.word (spF + 240#32) 40 rPackW).asSep ⋆ frM := by
    rw [hD1]; dsimp only at hM0
    rw [hCalM, extPointRegion_eq_pack40 (spF + 240#32) rxW ryW rzW rtW] at hM0
    exact sep_ac (by
      dsimp only [frM, spM, pPad0, pSigCopy, pTag1, pSv1, pRest, rPackW,
        pSig, pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hM0
  obtain ⟨_, st2, mW', hBM, hLM, hPc2, _, hSp2, hCal2, hM2⟩ :=
    bao1xBoot0_memcpy_aligned_correct env st1 frM spM (spF + 76#32) (spF + 240#32) 0x60013872#32
      40 (fun i => calW (calWords - 4 + i)) (fun i => frmW (19 + i)) rPackW hPc1
      ((evSt hR1 .sp (v := spF) (by rw [← hEq1]; try rfl)).trans hSpM.symm)
      (evSt hR1 .a0 (v := spF + 76#32) (by rw [← hEq1]; try rfl))
      (evSt hR1 .a1 (v := spF + 240#32) (by rw [← hEq1]; try rfl))
      (evSt hR1 .a2 (v := 160#32) (by rw [← hEq1]; try rfl))
      (evSt hR1 .ra (v := 0x60013872#32) (by rw [← hEq1]; try rfl)) (by decide) (by decide)
      hVHiM.1 (by dsimp only [spM]; rw [bv32_add_ofNat_toNat_ow (by omega)]; omega)
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (add_c_lt_st hSpFNW (by decide))
      (add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide)) (add_c_lt_st hSpFNW (by decide)) hMM
  let calW2 : Nat → BitVec 32 := fun i =>
    if i < calWords - 4 then calW i else mW' (i - (calWords - 4))
  have hCalG2 := glue_top_stack (spCal := spCal) (N := calWords) (k := 4)
    calW mW' (by omega) (by omega)
  have hSp2' : st2.mach.data.regs.get .sp = spF := hSp2.trans hSpM
  have hS0_2 : st2.mach.data.regs.get .s0 = vkPtr :=
    (hCal2 .s0 (by simp [rvCalleeSaved])).trans
      ((evSt hR1 .s0 (v := st0.mach.data.regs.get .s0) (by rw [← hEq1]; try rfl)).trans hS0_0)
  have hS1_2 : st2.mach.data.regs.get .s1 = msgPtr :=
    (hCal2 .s1 (by simp [rvCalleeSaved])).trans
      ((evSt hR1 .s1 (v := st0.mach.data.regs.get .s1) (by rw [← hEq1]; try rfl)).trans hS1_0)
  have hS2_2 : st2.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (hCal2 .s2 (by simp [rvCalleeSaved])).trans
      ((evSt hR1 .s2 (v := st0.mach.data.regs.get .s2) (by rw [← hEq1]; try rfl)).trans hS2_0)
  -- 2. Setup + ZERO-ASSUMPTION `is_small_order(spF + 76)` for `R` (`0x6001_3872..0x6001_387e`)
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.sp, .val spF)]
  have hAg2 : r2.agrees mEmpSt st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨by simp, hSp2', trivial⟩
  obtain ⟨cs3, st3, hT3, hB3, hL3, hPc3, hR3, hD3⟩ :=
    run_st_alu tr_st_c4 hcC4 hPc2 hAg2 (pc1 := PC_ED_IS_SMALL_ORDER) rfl
  have hEq3 := Option.some.inj hT3
  have hVCal2NW : WordNoWrap spCal calWords := ⟨hSpAl, by omega⟩
  obtain ⟨_, hVHiSO, hSpSO, hCalSO⟩ :=
    carve_top_stack_nw (by decide : 0 < 408) (calW := calW2) (by omega) hVCal2NW
  have hSpSO1632 : (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) + 1632#32 = spF := hSpSO
  have hVRExt : ExtPointValid (spF + 76#32) :=
    ⟨add_c_mod4_st hSpFAl (by decide) hSpFNW (by decide), add_c_lt_st hSpFNW (by decide)⟩
  have hRot4 : ∀ A B C D E : Mem 32 → Prop, A ⋆ B ⋆ C ⋆ D ⋆ E = B ⋆ C ⋆ D ⋆ (A ⋆ E) :=
    fun _ _ _ _ _ => by ac_rfl
  have hRot4Inv : ∀ A B C D E : Mem 32 → Prop, B ⋆ C ⋆ D ⋆ (A ⋆ E) = (A ⋆ B) ⋆ C ⋆ D ⋆ E :=
    fun _ _ _ _ _ => by ac_rfl
  let frSOR := pPad0 ⋆ pSigCopy ⋆ (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pSv1 ⋆
    VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ pSig ⋆ pRoL ⋆ pRoD ⋆ pRoI ⋆ frame
  have hMSOR : st3.mach.data.dmem =⋆
      (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) 408
        (fun i => calW2 (calWords - 408 + i))).asSep ⋆
      ExtPointRegion (spF + 76#32) rxW ryW rzW rtW ⋆ pRoOne ⋆
      ((CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆ frSOR) := by
    rw [hD3]
    have hM2' : st2.mach.data.dmem =⋆
        ((CryptoRegionV2.word spCal (calWords - 4) calW).asSep ⋆
         (CryptoRegionV2.word spM 4 mW').asSep) ⋆
        (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
        (pTag1 ⋆ (CryptoRegionV2.word (spF + 240#32) 40 rPackW).asSep) ⋆
        pRoOne ⋆ (pPad0 ⋆ pSigCopy ⋆ pSv1 ⋆ VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆
          pSig ⋆ pRoL ⋆ pRoD ⋆ pRoI ⋆ frame) :=
      sep_ac (by dsimp only [frM, pRest, pTag1]; ac_rfl) hM2
    rw [hCalG2, hCalSO, ← extPointRegion_eq_pack40 (spF + 76#32) rxW ryW rzW rtW, hScrG0] at hM2'
    exact sep_ac (hRot4 _ _ _ _ _) (sep_ac (sep_st_sor _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM2')
  obtain ⟨_, st4, soRHi', hBSOR, hLSOR, hPc4, hSp4, hCal4, hM4, hA0RCases, hA0RIff⟩ :=
    bao1xBoot0_ed_is_small_order_zeroAssump env st3
      ((CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆ frSOR)
      (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) (spF + 76#32)
      (fun i => calW2 (calWords - 408 + i)) rxW ryW rzW rtW 0x6001387c#32
      hPc3 ((evSt hR3 .sp (v := spF) (by rw [← hEq3]; try rfl)).trans hSpSO1632.symm)
      (evSt hR3 .a0 (v := spF + 76#32) (by rw [← hEq3]; try rfl))
      (evSt hR3 .ra (v := 0x6001387c#32) (by rw [← hEq3]; try rfl)) (by decide)
      hVHiSO hVRExt hBRX hBRY hBRZ hMSOR
  let calW4 : Nat → BitVec 32 := fun i =>
    if i < calWords - 408 then calW2 i else soRHi' (i - (calWords - 408))
  have hCalG4 := glue_top_stack (spCal := spCal) (N := calWords) (k := 408)
    calW2 soRHi' (by omega) (by omega)
  have hSp4' : st4.mach.data.regs.get .sp = spF := hSp4.trans hSpSO1632
  have hS0_4 : st4.mach.data.regs.get .s0 = vkPtr :=
    (hCal4 .s0 (by simp [curveCalleeRegs])).trans
      ((evSt hR3 .s0 (v := st2.mach.data.regs.get .s0) (by rw [← hEq3]; try rfl)).trans hS0_2)
  have hS1_4 : st4.mach.data.regs.get .s1 = msgPtr :=
    (hCal4 .s1 (by simp [curveCalleeRegs])).trans
      ((evSt hR3 .s1 (v := st2.mach.data.regs.get .s1) (by rw [← hEq3]; try rfl)).trans hS1_2)
  have hS2_4 : st4.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
    (hCal4 .s2 (by simp [curveCalleeRegs])).trans
      ((evSt hR3 .s2 (v := st2.mach.data.regs.get .s2) (by rw [← hEq3]; try rfl)).trans hS2_2)
  have hSmallRIff : st4.mach.data.regs.get .a0 = 1#32 ↔ edIsSmallOrder R :=
    hA0RIff.trans (edIsSmallOrder_mod_congr hRX hRY hRZ)
  obtain ⟨st5, hS5, hL5, hPc5, hR5, hD5⟩ := boot0Step_bne env hPc4 hBr387c (by decide)
  by_cases hSmR : edIsSmallOrder R
  · -- REJECT 1: `edIsSmallOrder R` -> `BNE` taken to `0x6001_388c`
    have hA0R1 : st4.mach.data.regs.get .a0 = 1#32 := hSmallRIff.mpr hSmR
    have hBr5 : (st4.mach.data.regs.get .a0 == st4.mach.data.regs.get .x0) = false := by
      rw [hA0R1]; rfl
    simp only [bne, hBr5, Bool.not_false, ↓reduceIte] at hPc5
    let frRejR := (CryptoRegionV2.word spCal calWords calW4).asSep ⋆
      pPad0 ⋆ pSigCopy ⋆ (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
      (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pRest
    obtain ⟨_, stF, hBRej, hLRej, hPcF, hSpF', hS0F, hS1F, hS2F, hA0F, hMF⟩ :=
      st_reject env st5 frRejR spF ra s0Init s1Init s2Init svW1 hPc5 (by rw [hR5]; exact hSp4')
        hRaAl hVSv1 hSv0 hSv1 hSv2 hSv3 (by
          rw [hD5, extPointRegion_eq_pack40 (spF + 76#32) rxW ryW rzW rtW] at *
          have hM4' : st4.mach.data.dmem =⋆
              ((CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆
               (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) 408
                 soRHi').asSep) ⋆
              (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆ pRoOne ⋆ frSOR :=
            sep_ac (hRot4Inv _ _ _ _ _) hM4
          rw [hCalG4] at hM4'
          exact sep_ac (by dsimp only [frSOR, frRejR, pSv1, pRest]; ac_rfl) hM4')
    obtain ⟨frmWF, hFrmGF⟩ := st_glue104 spF frmW sigB rPackW scrW0 svW1
    refine ⟨_, stF, calW4, frmWF,
      (((hB1.trans hBM).trans hB3).trans hBSOR).trans ((boot0Steps_one hS5).trans hBRej),
      ⟨[], by rw [hLRej, hL5, hLSOR, hL3, hLM, hL1, hLPre0]; rfl, Or.inl rfl⟩,
      hPcF, hSpF'.trans hSp0Eq.symm, hS0F, hS1F, hS2F, ?_, Or.inr hA0F,
      fun _ h0 => absurd (hA0F.symm.trans h0) (by decide), fun _ h => absurd hSmR h⟩
    have hMF' : stF.mach.data.dmem =⋆
        (CryptoRegionV2.word spCal calWords calW4).asSep ⋆
        (pPad0 ⋆ pSigCopy ⋆ (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
         (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pSv1) ⋆ pRest :=
      sep_ac (by dsimp only [frRejR, pSv1]; ac_rfl) hMF
    rw [hFrmGF] at hMF'
    exact sep_ac (by dsimp only [pRest, pSig, pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hMF'
  · -- `¬edIsSmallOrder R`: `BNE` not taken -> `0x6001_387e` -> `is_small_order(vkPtr + 32)` for `A`
    have hA0R0 : st4.mach.data.regs.get .a0 = 0#32 :=
      hA0RCases.resolve_right (fun h1 => hSmR (hSmallRIff.mp h1))
    have hBr5 : (st4.mach.data.regs.get .a0 == st4.mach.data.regs.get .x0) = true := by
      rw [hA0R0]; rfl
    simp only [bne, hBr5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPc5
    let r5 := mkCryptoRegsV2 st5.mach.data.regs [(.sp, .val spF), (.s0, .val vkPtr)]
    have hAg5 : r5.agrees mEmpSt st5.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, by rw [hR5]; exact hSp4', trivial⟩
      · exact ⟨by simp, by rw [hR5]; exact hS0_4, trivial⟩
    obtain ⟨cs6, st6, hT6, hB6, hL6, hPc6, hR6, hD6⟩ :=
      run_st_alu tr_st_c5 hcC5 hPc5 hAg5 (pc1 := PC_ED_IS_SMALL_ORDER) rfl
    have hEq6 := Option.some.inj hT6
    have hVAExt : ExtPointValid (vkPtr + 32#32) :=
      ⟨add_c_mod4_st hVkAl (by decide) hVkWrap (by decide), add_c_lt_st hVkWrap (by decide)⟩
    let frSOA := pPad0 ⋆ pSigCopy ⋆ (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
      (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pSv1 ⋆
      (CryptoRegionV2.byte vkPtr 32 pkB).asSep ⋆ pSig ⋆ pRoL ⋆ pRoD ⋆ pRoI ⋆ frame
    have hMSOA : st6.mach.data.dmem =⋆
        (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) 408 soRHi').asSep ⋆
        ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆ pRoOne ⋆
        ((CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆ frSOA) := by
      rw [hD6, hD5]; rw [extPointRegion_eq_pack40 (spF + 76#32) rxW ryW rzW rtW] at hM4
      have h1 : st4.mach.data.dmem =⋆
          (CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆
          (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) 408 soRHi').asSep ⋆
          (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆ pRoOne ⋆ frSOR :=
        sep_ac (hRot4 _ _ _ _ _).symm hM4
      exact sep_ac (hRot4 _ _ _ _ _) (sep_ac (sep_st_soa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) h1)
    obtain ⟨_, st7, soAHi', hBSOA, hLSOA, hPc7, hSp7, hCal7, hM7, hA0ACases, hA0AIff⟩ :=
      bao1xBoot0_ed_is_small_order_zeroAssump env st6
        ((CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆ frSOA)
        (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) (vkPtr + 32#32)
        soRHi' axW ayW azW atW 0x6001388a#32
        hPc6 ((evSt hR6 .sp (v := spF) (by rw [← hEq6]; try rfl)).trans hSpSO1632.symm)
        (evSt hR6 .a0 (v := vkPtr + 32#32) (by rw [← hEq6]; try rfl))
        (evSt hR6 .ra (v := 0x6001388a#32) (by rw [← hEq6]; try rfl)) (by decide)
        hVHiSO hVAExt hBX hBY hBZ hMSOA
    let calW7 : Nat → BitVec 32 := fun i =>
      if i < calWords - 408 then calW2 i else soAHi' (i - (calWords - 408))
    have hCalG7 := glue_top_stack (spCal := spCal) (N := calWords) (k := 408)
      calW2 soAHi' (by omega) (by omega)
    have hSp7' : st7.mach.data.regs.get .sp = spF := hSp7.trans hSpSO1632
    have hS0_7 : st7.mach.data.regs.get .s0 = vkPtr :=
      (hCal7 .s0 (by simp [curveCalleeRegs])).trans
        ((evSt hR6 .s0 (v := vkPtr) (by rw [← hEq6]; try rfl)))
    have hS1_7 : st7.mach.data.regs.get .s1 = msgPtr :=
      (hCal7 .s1 (by simp [curveCalleeRegs])).trans
        ((evSt hR6 .s1 (v := st5.mach.data.regs.get .s1) (by rw [← hEq6]; try rfl)).trans
          (by rw [hR5]; exact hS1_4))
    have hS2_7 : st7.mach.data.regs.get .s2 = BitVec.ofNat 32 msg.length :=
      (hCal7 .s2 (by simp [curveCalleeRegs])).trans
        ((evSt hR6 .s2 (v := st5.mach.data.regs.get .s2) (by rw [← hEq6]; try rfl)).trans
          (by rw [hR5]; exact hS2_4))
    have hSmallAIff : st7.mach.data.regs.get .a0 = 1#32 ↔ edIsSmallOrder A :=
      hA0AIff.trans (edIsSmallOrder_mod_congr hAX hAY hAZ)
    obtain ⟨st8, hS8, hL8, hPc8, hR8, hD8⟩ := boot0Step_beq env hPc7 hBr388a (by decide)
    by_cases hSmA : edIsSmallOrder A
    · -- REJECT 2: `edIsSmallOrder A` -> `BEQ` not taken -> fallthrough `0x6001_388c`
      have hA0A1 : st7.mach.data.regs.get .a0 = 1#32 := hSmallAIff.mpr hSmA
      have hBr8 : (st7.mach.data.regs.get .a0 == st7.mach.data.regs.get .x0) = false := by
        rw [hA0A1]; rfl
      simp only [hBr8, Bool.false_eq_true, ↓reduceIte] at hPc8
      let frRejA := (CryptoRegionV2.word spCal calWords calW7).asSep ⋆
        pPad0 ⋆ pSigCopy ⋆ (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
        (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pRest
      obtain ⟨_, stF, hBRej, hLRej, hPcF, hSpF', hS0F, hS1F, hS2F, hA0F, hMF⟩ :=
        st_reject env st8 frRejA spF ra s0Init s1Init s2Init svW1 hPc8 (by rw [hR8]; exact hSp7')
          hRaAl hVSv1 hSv0 hSv1 hSv2 hSv3 (by
            rw [hD8]
            have hM7' : st7.mach.data.dmem =⋆
                ((CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆
                 (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) 408
                   soAHi').asSep) ⋆
                ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆ pRoOne ⋆ frSOA :=
              sep_ac (hRot4Inv _ _ _ _ _) hM7
            rw [hCalG7] at hM7'
            exact sep_ac
              (by dsimp only [frSOA, frRejA, pSv1, pRest, VerifyingKeyRegion]; ac_rfl) hM7')
      obtain ⟨frmWF, hFrmGF⟩ := st_glue104 spF frmW sigB rPackW scrW0 svW1
      refine ⟨_, stF, calW7, frmWF,
        (((((hB1.trans hBM).trans hB3).trans hBSOR).trans (boot0Steps_one hS5)).trans
          ((hB6.trans hBSOA).trans (boot0Steps_one hS8))).trans hBRej,
        ⟨[], by rw [hLRej, hL8, hLSOA, hL6, hL5, hLSOR, hL3, hLM, hL1, hLPre0]; rfl,
          Or.inl rfl⟩,
        hPcF, hSpF'.trans hSp0Eq.symm, hS0F, hS1F, hS2F, ?_, Or.inr hA0F,
        fun _ h0 => absurd (hA0F.symm.trans h0) (by decide), fun _ _ h => absurd hSmA h⟩
      have hMF' : stF.mach.data.dmem =⋆
          (CryptoRegionV2.word spCal calWords calW7).asSep ⋆
          (pPad0 ⋆ pSigCopy ⋆ (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
           (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pSv1) ⋆ pRest :=
        sep_ac (by dsimp only [frRejA, pSv1]; ac_rfl) hMF
      rw [hFrmGF] at hMF'
      exact sep_ac (by dsimp only [pRest, pSig, pRoL, pRoOne, pRoD, pRoI, spF]; ac_rfl) hMF'
    · -- ALL STRICT GATES PASSED: `BEQ` taken -> `0x6001_38a2` -> `verify_raw` + `memcmp` + epilogue
      have hA0A0 : st7.mach.data.regs.get .a0 = 0#32 :=
        hA0ACases.resolve_right (fun h1 => hSmA (hSmallAIff.mp h1))
      have hBr8 : (st7.mach.data.regs.get .a0 == st7.mach.data.regs.get .x0) = true := by
        rw [hA0A0]; rfl
      simp only [hBr8, ↓reduceIte] at hPc8
      have hM8 : st8.mach.data.dmem =⋆
          (CryptoRegionV2.word spCal calWords calW7).asSep ⋆ pPad0 ⋆ pSigCopy ⋆
          (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
          (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pSv1 ⋆ pRest := by
        rw [hD8]
        have hM7a : st7.mach.data.dmem =⋆
            (CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆
            (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) 408
              soAHi').asSep ⋆
            ExtPointRegion (vkPtr + 32#32) axW ayW azW atW ⋆ pRoOne ⋆ frSOA :=
          sep_ac (hRot4 _ _ _ _ _).symm hM7
        have hM7' : st7.mach.data.dmem =⋆
            ((CryptoRegionV2.word spCal (calWords - 408) calW2).asSep ⋆
             (CryptoRegionV2.word (spCal + BitVec.ofNat 32 (4 * (calWords - 408))) 408
               soAHi').asSep) ⋆
            (pPad0 ⋆ pSigCopy ⋆ (CryptoRegionV2.word (spF + 76#32) 40 rPackW).asSep ⋆
             (CryptoRegionV2.word (spF + 236#32) 41 scrW0).asSep ⋆ pSv1 ⋆ pRest) :=
          sep_ac (sep_st_m7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hM7a
        rw [hCalG7] at hM7'; exact sep_ac (by ac_rfl) hM7'
      have hTot8 : ∃ totW, st8.mach.data.dmem =⋆
          (CryptoRegionV2.word spCal (calWords + 104) totW).asSep ⋆ pRest := by
        obtain ⟨f8W, hf8W⟩ := st_glue104 spF frmW sigB rPackW scrW0 svW1
        obtain ⟨totW, hTotW⟩ := wordRegionV2_glue2 spCal calWords 104 calW7 f8W (by omega)
        refine ⟨totW, ?_⟩
        rw [← hTotW]
        change st8.mach.data.dmem =⋆
          ((CryptoRegionV2.word spCal calWords calW7).asSep ⋆
           (CryptoRegionV2.word spF 104 f8W).asSep) ⋆ pRest
        rw [← hf8W]; exact sep_ac (by dsimp only [pPad0, pSigCopy, pSv1]; ac_rfl) hM8
      obtain ⟨totW8, hTot8⟩ := hTot8
      have hLay8 : Bao1xMmioMemLayout st8.mach.data.dmem := hLayF totW8 st8.mach.data.dmem hTot8
      have hMsg8 : MemReadsBytes st8.mach.data.dmem msgPtr msg :=
        hMsgF totW8 st8.mach.data.dmem hTot8
      have hMsgDisjSt :=
        msgPreservingFrame_disjoint_span hMsgF hSpSram (by omega) hMsgWrap hTot8
      have hLPre8 : st8.mmioLog = stEntry.mmioLog :=
        hL8.trans (hLSOA.trans (hL6.trans (hL5.trans (hLSOR.trans (hL3.trans (hLM.trans
          (hL1.trans hLPre0)))))))
      obtain ⟨_, stF, calWF, frmWF, rCalcB, hBP3, hRdsAll, hPcF, hSpF', hS0F, hS1F, hS2F, hMF,
              hCases, hRCalcSpec, hA0Iff⟩ :=
        st_phase3_verify_raw_memcmp env ow calWords hCal.2 stEntry st8 hLPre8 frame spCal vkPtr
          msgPtr sigPtr ra s0Init s1Init s2Init calW7 frmW axW ayW azW atW rPackW scrW0 svW1 pkB
          sigB msg A hPc8 (by rw [hR8]; exact hSp7') (by rw [hR8]; exact hS0_7)
          (by rw [hR8]; exact hS1_7) (by rw [hR8]; exact hS2_7) hRaAl hSpAl hSpSram hVkAl hVkWrap
          hVkDom hMsgLen hMsgWrap hMsgDisjSt hRemAl hBX hBY hBZ hBT hAX hAY hAZ hAT hSLt hSv0 hSv1
          hSv2 hSv3 hLay8 hMsg8
          (sep_ac (by
            dsimp only [pPad0, pSigCopy, pSv1, pRest, pSig, pRoL, pRoOne, pRoD, pRoI, spF]
            ac_rfl) hM8)
      refine ⟨_, stF, calWF, frmWF,
        (((((hB1.trans hBM).trans hB3).trans hBSOR).trans (boot0Steps_one hS5)).trans
          ((hB6.trans hBSOA).trans (boot0Steps_one hS8))).trans hBP3,
        hRdsAll, hPcF, hSpF', hS0F, hS1F, hS2F, hMF, hCases,
        fun hCh h0 => ⟨hSmR, hSmA, Eq.subst
          (motive := fun x => VerifyRawRCalcSpec false pkL rL sL msg A x)
          (hA0Iff.mp h0) (hRCalcSpec hCh)⟩,
        fun hCh _ _ => ⟨rCalcB, hRCalcSpec hCh, hA0Iff⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
