/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldAdd
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Core 2 Mod-N Operations: `csub_n0`/`csub_n`, `cneg_n`, `add_mod_n` (`Ecdsa4Bio.Core2ModNOps`)

Verifies `csub_n0` (`0x0628`), `csub_n` (`0x062a`), `cneg_n` (`0x0658`), and `add_mod_n`
(`0x0674`) in `c2ModNImg`, linking directly to `P256FieldMath.csubN_spec` and lifting all
three to `SeqCore.CoreIoExec` over Core 2's `.text` image.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem sl_lw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off n : Nat} {tr : LeakTrace 32} {rd rs : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    {addr v : BitVec 32} {R : Mem 32 → Prop}
    (haddr : rf.get rs + imm.toBitVec.setWidth 32 = addr)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R) (hal : isAligned .W32 addr = true)
    (hcont : ∀ rf', rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + n)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) n, .load addr .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((n, ⟨.LW rd ⟨rs, imm⟩⟩) :: rest) Q := by
  refine sl_lw (v := v) (haddr ▸ hmem) (haddr ▸ hal) fun r hr => ?_
  rw [haddr]
  exact hcont r hr

private theorem sl_sw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off n : Nat} {tr : LeakTrace 32} {rs1 rs2 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    {addr old v : BitVec 32} {R : Mem 32 → Prop}
    (haddr : rf.get rs1 + imm.toBitVec.setWidth 32 = addr) (hv : rf.get rs2 = v)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec old).At addr) ⋆ R) (hal : isAligned .W32 addr = true)
    (hcont : ∀ dm', (dm' =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + n)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) n, .store addr .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((n, ⟨.SW rs2 ⟨rs1, imm⟩⟩) :: rest) Q := by
  refine sl_sw (old := UInt32.ofBitVec old) (R := R) (haddr ▸ hmem) (haddr ▸ hal) fun d hd => ?_
  rw [haddr, hv] at hd
  rw [haddr]
  exact hcont d hd

private theorem c2ModN_fit' : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
  rw [c2ModNWords_length]
  decide

private theorem sp48_props {sp : BitVec 32} (hspAl : isAligned .W32 sp = true) :
    let sp0 := sp - 48#32
    sp + (-48 : Int64).toBitVec.setWidth 32 = sp0 ∧ isAligned .W32 sp0 = true ∧
    sp0 + 32#32 = sp - 16#32 ∧ sp0 + 36#32 = sp - 12#32 ∧
    sp0 + 40#32 = sp - 8#32 ∧ sp0 + 48#32 = sp := by
  refine ⟨by rw [show (-48 : Int64).toBitVec.setWidth 32 = -48#32 from rfl, BitVec.sub_eq_add_neg],
    ?_,
    by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-48#32 : BitVec 32) + 48#32 = 0#32 from rfl, BitVec.add_zero]⟩
  rw [show sp - 48#32 = sp + BitVec.ofNat 32 (2 ^ 32 - 48) by rw [BitVec.sub_eq_add_neg]; rfl]
  exact isAligned_w32_add hspAl (2 ^ 32 - 48) (by decide)

private noncomputable abbrev preCsub0 : List (Nat × Instr) :=
  sub8InitBody ++ sub8LoopBody ++
  [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
   (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)] ++ csel8LoopBody ++
  [(2, ⟨.BNE .a5 .x0 (.int64 (-20))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
   (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]

private noncomputable abbrev preCsub : List (Nat × Instr) :=
  preCsub0 ++ [(2, ⟨.ADDI .a1 .x0 (.int64 0)⟩)]

private noncomputable abbrev preFin1 : List (Nat × Instr) :=
  preCsub ++ csubNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-88))⟩)] ++ csubNMidBody

private noncomputable abbrev preCneg : List (Nat × Instr) :=
  preFin1 ++ csnFin1Body ++ [(2, ⟨.JAL .ra (.int64 (-64))⟩)] ++ csnFin2Body ++
  [(2, ⟨.JALR .x0 .ra (.int64 0)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)]

private noncomputable abbrev preAddInit : List (Nat × Instr) :=
  preCneg ++ cnegNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-134))⟩)] ++ cnegNMidBody ++
  [(2, ⟨.JAL .x0 (.int64 (-42))⟩)]

/-! ## 1. Pure Arithmetic Helpers for `csub_n`, `cneg_n`, `add_mod_n` -/

private theorem bv32_add_neg1_succ' (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add, show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl,
    BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

private theorem bv32_ofNat_ne_zero'' {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun h => by
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2] at this
  omega

private theorem bv32_eq01_of_le1 {x : BitVec 32} (h : x.toNat ≤ 1) : x = 0#32 ∨ x = 1#32 := by
  rcases (by omega : x.toNat = 0 ∨ x.toNat = 1) with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem csub_mask_sshift (c b : BitVec 32) (hc : c = 0#32 ∨ c = 1#32)
    (hb : b = 0#32 ∨ b = 1#32) :
    (c - b).sshiftRight 31 =
      if (c == 0#32 && b == 1#32) then BitVec.allOnes 32 else 0#32 := by
  rcases hc with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem csubN_eval_eq {xs : List (BitVec 32)} {carry : BitVec 32}
    (hx : xs.length = 8) (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt : evalWords32 xs + carry.toNat * 2 ^ 256 < 2 * n256) :
    let (cand, b) := feSub8Words xs constNWords 0#32
    let keep := (carry == 0#32 && b == 1#32)
    evalWords32 (if keep then xs else cand) = csubN (evalWords32 xs + carry.toNat * 2 ^ 256) ∧
    (if keep then xs else cand).length = 8 := by
  have ⟨hclen, hble, heval⟩ := feSub8Words_spec xs constNWords 0#32 hx constNWords_length
    (by decide)
  rw [evalWords32_constNWords] at heval
  have hltX := evalWords32_8_lt hx
  have hltC := evalWords32_8_lt hclen
  have hNlt := n256_lt_pow256
  have hb01 := bv32_eq01_of_le1 hble
  have hev' : evalWords32 (feSub8Words xs constNWords 0#32).1 + n256 =
      evalWords32 xs + 2 ^ 256 * (feSub8Words xs constNWords 0#32).2.toNat := by simpa using heval
  dsimp only
  rcases hc with rfl | rfl <;> rcases hb01 with hb | hb <;> rw [hb] at hev' ⊢
  · simp only [beq_self_eq_true, show (0#32 == 1#32) = false from rfl, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, csubN, BitVec.toNat_ofNat] at hev' ⊢
    exact ⟨by split <;> omega, hclen⟩
  · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, csubN, BitVec.toNat_ofNat] at hev' ⊢
    exact ⟨by split <;> omega, hx⟩
  · simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.one_mul, Nat.zero_mod, Nat.mul_zero,
      Nat.add_zero] at hlt hev'
    exact absurd (by omega : evalWords32 xs < n256) (by omega)
  · simp only [show (1#32 == 0#32) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      csubN, BitVec.toNat_ofNat] at hev' ⊢
    exact ⟨by split <;> omega, hclen⟩

private theorem cnegN_eval_eq {xs : List (BitVec 32)} (neg : Bool)
    (hx : xs.length = 8) (hlt : evalWords32 xs < n256) :
    let (cand, _) := feSub8Words constNWords xs 0#32
    evalWords32 (if !neg then xs else cand) =
      (if neg then n256 - evalWords32 xs else evalWords32 xs) ∧
    (if !neg then xs else cand).length = 8 := by
  have ⟨hclen, _, heval⟩ := feSub8Words_spec constNWords xs 0#32 constNWords_length hx (by decide)
  rw [evalWords32_constNWords] at heval
  have hltC := evalWords32_8_lt hclen
  have hNlt := n256_lt_pow256
  have hev' : evalWords32 (feSub8Words constNWords xs 0#32).1 + evalWords32 xs =
      n256 + 2 ^ 256 * (feSub8Words constNWords xs 0#32).2.toNat := by simpa using heval
  cases neg
  · exact ⟨rfl, hx⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, hclen⟩

/-! ## 2. Exact Constant PC Traces for `csnFin`, `csub_n`, `csub_n0`, `cneg_n`, `add_mod_n` -/

noncomputable def csnFinPcs : List (BitVec 32) :=
  [0x0648#32, 0x064a#32, 0x064c#32] ++ csel8Pcs ++ [0x064e#32, 0x0650#32, 0x0652#32, 0x0654#32]

noncomputable def csubNPcs : List (BitVec 32) :=
  [0x062a#32, 0x062c#32, 0x062e#32, 0x0630#32, 0x0632#32, 0x0634#32, 0x0636#32, 0x0638#32,
    0x063c#32] ++
  sub8BufPcs ++ [0x063e#32, 0x0640#32, 0x0644#32] ++ csnFinPcs

noncomputable def csubN0Pcs : List (BitVec 32) := 0x0628#32 :: csubNPcs

noncomputable def cnegNPcs : List (BitVec 32) :=
  [0x0658#32, 0x065a#32, 0x065c#32, 0x065e#32, 0x0660#32, 0x0662#32, 0x0664#32, 0x0666#32,
    0x066a#32] ++
  sub8BufPcs ++ [0x066c#32, 0x066e#32, 0x0672#32] ++ csnFinPcs

noncomputable def addModNLoopPcs : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 =>
    [ 0x067a#32, 0x067c#32, 0x067e#32, 0x0680#32, 0x0684#32, 0x0686#32
    , 0x068a#32, 0x068c#32, 0x0690#32, 0x0692#32, 0x0694#32, 0x0696#32, 0x0698#32 ] ++
    addModNLoopPcs n

noncomputable def addModNPcs : List (BitVec 32) :=
  [0x0674#32, 0x0676#32, 0x0678#32] ++ addModNLoopPcs 8 ++ [0x069a#32, 0x069c#32] ++ csubNPcs

/-! ## 3. Shared Epilogue `.Lcsn_fin` (`0x0648`), `csub_n` (`0x062a`), `csub_n0` (`0x0628`) -/

private theorem csnFin_ct {sp0 valPtr ra savedA1 : BitVec 32} {xs cand : List (BitVec 32)}
    {R : Mem 32 → Prop} (keep : Bool)
    (hspAl : isAligned .W32 sp0 = true) (hvAl : isAligned .W32 valPtr = true)
    (hraEven : ra.getLsbD 0 = false) (hxL : xs.length = 8) (hcL : cand.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (hsp : rf0.get .sp = sp0) (ht0 : rf0.get .t0 = if keep then BitVec.allOnes 32 else 0#32)
    (hmem : dm0 =⋆ WordsAt valPtr xs ⋆ WordsAt sp0 cand ⋆
      Eq ((UInt32.ofBitVec ra).At (sp0 + 32#32)) ⋆ Eq ((UInt32.ofBitVec valPtr).At (sp0 + 36#32)) ⋆
      Eq ((UInt32.ofBitVec savedA1).At (sp0 + 40#32)) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt valPtr (if keep then xs else cand) ⋆ WordsAt sp0 cand ⋆
          Eq ((UInt32.ofBitVec ra).At (sp0 + 32#32)) ⋆
          Eq ((UInt32.ofBitVec valPtr).At (sp0 + 36#32)) ⋆
          Eq ((UInt32.ofBitVec savedA1).At (sp0 + 40#32)) ⋆ R) ∧
        st.ms.data.regs.get .a0 = valPtr ∧ st.ms.data.regs.get .sp = sp0 + 48#32 ∧
        st.ms.data.regs.get .ra = ra ∧ fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ csnFinPcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x64⟩, tr0⟩ := by
  have hfin1Chk := checkStraightLineBlock_of_halfStream (h0 := 50) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preFin1) (mid := csnFin1Body)
      (by simpa [preFin1, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hjalCsel := fetchDecode_of_halfStream_single (h0 := 52) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preFin1 ++ csnFin1Body) (mid := [(2, ⟨.JAL .ra (.int64 (-64))⟩)])
      (by simpa [preFin1, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hfin2Chk := checkStraightLineBlock_of_halfStream (h0 := 53) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preFin1 ++ csnFin1Body ++ [(2, ⟨.JAL .ra (.int64 (-64))⟩)])
      (mid := csnFin2Body)
      (by simpa [preFin1, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hretFd := fetchDecode_of_halfStream_single (h0 := 56) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preFin1 ++ csnFin1Body ++ [(2, ⟨.JAL .ra (.int64 (-64))⟩)] ++ csnFin2Body)
      (mid := [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)])
      (by simpa [preFin1, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hfin1Chk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x68 ∧ st.ms.data.dmem = dm0 ∧
      st.ms.data.regs.get .a0 = valPtr ∧ st.ms.data.regs.get .a1 = sp0 ∧
      st.ms.data.regs.get .t0 = (if keep then BitVec.allOnes 32 else 0#32) ∧
      st.ms.data.regs.get .sp = sp0 ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ [0x0648#32, 0x064a#32]) ?_) ?_
  · unfold csnFin1Body
    refine sl_lw_at (v := valPtr) (by rw [hsp]; rfl) (by ecancel)
      (isAligned_w32_add hspAl 36 (by decide)) fun r1 hr1 => ?_
    refine sl_add (v := sp0) (by rw [hr1]; rget_simp; exact hsp) fun r2 hr2 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl,
      (by rw [hr2, hr1]; rget_simp), (by rw [hr2]; rget_simp),
      (by rw [hr2, hr1]; rget_simp; exact ht0), (by rw [hr2, hr1]; rget_simp; exact hsp),
      by repeat rw [fetchPcsOfLeak_append]
         simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, rfl, ha0_1, ha1_1, ht0_1, hsp_1, htr1⟩
    refine byteStepCT_jal_step hjalCsel (tgtOff := 0x28) (by decide) (by decide) ?_
    refine eventually_trans _ _ _ _
      (csel8_ct keep hvAl hspAl (ra := 0x064e#32) (by decide) hxL hcL
        (rf1.set .ra (0x05e4#32 + BitVec.ofNat 32 (0x68 + 2))) dm1 cs1 _
        (by rget_simp; exact ha0_1) (by rget_simp; exact ha1_1)
        (by rget_simp; exact ht0_1) (by rget_simp; decide) (by ecancel)) ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩ ⟨hpc2, hmem2, hsp2, _, htr2⟩
    have hpc2' : pc2 = pcAt 0x05e4#32 0x6a := hpc2
    subst hpc2'
    rw [RegFile.get_set_of_ne _ (by decide), hsp_1] at hsp2
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hfin2Chk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x70 ∧ st.ms.data.dmem = dm2 ∧
        st.ms.data.regs.get .a0 = valPtr ∧ st.ms.data.regs.get .sp = sp0 + 48#32 ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr2 ++ [0x064e#32, 0x0650#32, 0x0652#32]) ?_) ?_
    · unfold csnFin2Body
      refine sl_lw_at (v := ra) (by rw [hsp2]; rfl) (by ecancel)
        (isAligned_w32_add hspAl 32 (by decide)) fun r3 hr3 => ?_
      refine sl_lw_at (v := valPtr) (by rw [hr3]; rget_simp; rw [hsp2]; rfl) (by ecancel)
        (isAligned_w32_add hspAl 36 (by decide)) fun r4 hr4 => ?_
      refine sl_addi (v := sp0 + 48#32) (by rw [hr4, hr3]; rget_simp; rw [hsp2]; rfl)
        fun r5 hr5 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hr5, hr4]; rget_simp), (by rw [hr5]; rget_simp),
        (by rw [hr5, hr4, hr3]; rget_simp),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdmF, ha0F, hspF, hraF, htrF⟩
      dsimp only at hdmF ha0F hspF hraF htrF htr2 htr1
      exact byteStepCT_jr_done hretFd hraF hraEven ⟨rfl, hdmF ▸ (by ecancel), ha0F, hspF, hraF, by
        dsimp only; rw [fetchPcsOfLeak_append, htrF, htr2, fetchPcsOfLeak_append, htr1]
        simp only [fetchPcsOfLeak, csnFinPcs, List.append_assoc, List.cons_append, List.nil_append]
        rfl⟩

/-- **`csub_n` (`0x062a`) Exact CT & Separation Spec (`csubN_spec`).** -/
theorem csubN_ct {sp valPtr carry ra : BitVec 32} {xs oldCand : List (BitVec 32)}
    {oRa oA0 oA1 : BitVec 32} {R : Mem 32 → Prop}
    (hspAl : isAligned .W32 sp = true) (hvAl : isAligned .W32 valPtr = true)
    (hraEven : ra.getLsbD 0 = false) (hxL : xs.length = 8) (hoL : oldCand.length = 8)
    (hc : carry = 0#32 ∨ carry = 1#32)
    (hlt : evalWords32 xs + carry.toNat * 2 ^ 256 < 2 * n256)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (hsp : rf0.get .sp = sp) (ha0 : rf0.get .a0 = valPtr)
    (ha1 : rf0.get .a1 = carry) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ (res cand : List (BitVec 32)), res.length = 8 ∧ cand.length = 8 ∧
          evalWords32 res = csubN (evalWords32 xs + carry.toNat * 2 ^ 256) ∧
          (st.ms.data.dmem =⋆ WordsAt valPtr res ⋆ WordsAt 0x0a90#32 constNWords ⋆
            WordsAt (sp - 48#32) cand ⋆
            Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
            Eq ((UInt32.ofBitVec valPtr).At (sp - 12#32)) ⋆
            Eq ((UInt32.ofBitVec carry).At (sp - 8#32)) ⋆ R)) ∧
        st.ms.data.regs.get .a0 = valPtr ∧
        st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ csubNPcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x46⟩, tr0⟩ := by
  have hpreChk := checkStraightLineBlock_of_halfStream (h0 := 35) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCsub) (mid := csubNPreBody)
      (by simpa [preCsub, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hjalSub := fetchDecode_of_halfStream_single (h0 := 44) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCsub ++ csubNPreBody) (mid := [(2, ⟨.JAL .ra (.int64 (-88))⟩)])
      (by simpa [preCsub, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hmidChk := checkStraightLineBlock_of_halfStream (h0 := 45) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCsub ++ csubNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-88))⟩)])
      (mid := csubNMidBody)
      (by simpa [preCsub, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  let sp0 := sp - 48#32
  have ⟨hsp0Eq, hsp0Al, h32, h36, h40, h48⟩ := sp48_props hspAl
  rw [← h32, ← h36, ← h40] at hmem
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hpreChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x58 ∧
      (st.ms.data.dmem =⋆ WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt sp0 oldCand ⋆ Eq ((UInt32.ofBitVec ra).At (sp0 + 32#32)) ⋆
        Eq ((UInt32.ofBitVec valPtr).At (sp0 + 36#32)) ⋆
        Eq ((UInt32.ofBitVec carry).At (sp0 + 40#32)) ⋆ R) ∧
      st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .a0 = sp0 ∧
      st.ms.data.regs.get .a1 = valPtr ∧ st.ms.data.regs.get .a2 = 0x0a90#32 ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
        [0x062a#32, 0x062c#32, 0x062e#32, 0x0630#32, 0x0632#32, 0x0634#32, 0x0636#32,
          0x0638#32]) ?_) ?_
  · unfold csubNPreBody
    refine sl_addi (v := sp0) (by rw [hsp]; exact hsp0Eq) fun r1 hr1 => ?_
    refine sl_sw_at (old := oRa) (v := ra) (by rw [hr1]; rget_simp; rfl)
      (by rw [hr1]; rget_simp; exact hra) (by ecancel) (isAligned_w32_add hsp0Al 32 (by decide))
      fun d1 hd1 => ?_
    refine sl_sw_at (old := oA0) (v := valPtr) (by rw [hr1]; rget_simp; rfl)
      (by rw [hr1]; rget_simp; exact ha0) (by ecancel) (isAligned_w32_add hsp0Al 36 (by decide))
      fun d2 hd2 => ?_
    refine sl_sw_at (old := oA1) (v := carry) (by rw [hr1]; rget_simp; rfl)
      (by rw [hr1]; rget_simp; exact ha1) (by ecancel) (isAligned_w32_add hsp0Al 40 (by decide))
      fun d3 hd3 => ?_
    refine sl_add (v := valPtr) (by rw [hr1]; rget_simp; exact ha0) fun r2 hr2 => ?_
    refine sl_add (v := sp0) (by rw [hr2, hr1]; rget_simp) fun r3 hr3 => ?_
    refine sl_lui (v := 0x1000#32) rfl fun r4 hr4 => ?_
    refine sl_addi (v := 0x0a90#32) (by rw [hr4]; rget_simp; decide) fun r5 hr5 => ?_
    refine execStraightLineCT_nil ⟨rfl, (by dsimp only [sp0] at hd3 ⊢; ecancel),
      (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp), (by rw [hr5, hr4, hr3]; rget_simp),
      (by rw [hr5, hr4, hr3, hr2]; rget_simp), (by rw [hr5]; rget_simp),
      by repeat rw [fetchPcsOfLeak_append]
         simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, hmem1, hsp1, ha0_1, ha1_1, ha2_1, htr1⟩
    refine byteStepCT_jal_step hjalSub (tgtOff := 0) (by decide) (by decide) ?_
    let Fsub := WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      Eq ((UInt32.ofBitVec ra).At (sp0 + 32#32)) ⋆ Eq ((UInt32.ofBitVec valPtr).At (sp0 + 36#32)) ⋆
      Eq ((UInt32.ofBitVec carry).At (sp0 + 40#32)) ⋆ R
    refine eventually_trans _ _ _ _
      (sub8Buf_ct (b := 0x0a90#32) (F := Fsub) hsp0Al hvAl (by decide) (ra := 0x063e#32) (by decide)
        hoL hxL constNWords_length
        (rf1.set .ra (0x05e4#32 + BitVec.ofNat 32 (0x58 + 2))) dm1 cs1 _
        (by rget_simp; exact ha0_1) (by rget_simp; exact ha1_1)
        (by rget_simp; exact ha2_1) (by rget_simp; decide)
        (by dsimp only [Fsub, sp0] at hmem1 ⊢; ecancel) ⟨_, by dsimp only [Fsub]; ecancel⟩
        ⟨_, by dsimp only [Fsub]; ecancel⟩) ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩ ⟨hpc2, hmem2, ht0_2, hsp2, _, htr2⟩
    have hpc2' : pc2 = pcAt 0x05e4#32 0x5a := hpc2
    subst hpc2'
    rw [RegFile.get_set_of_ne _ (by decide), hsp1] at hsp2
    rcases hsubEq : feSub8Words xs constNWords 0#32 with ⟨cand, b⟩
    rw [hsubEq] at hmem2 ht0_2
    dsimp only at hmem2 ht0_2
    have ⟨hcL, hble, _⟩ := feSub8Words_spec xs constNWords 0#32 hxL constNWords_length (by decide)
    rw [hsubEq] at hcL hble
    dsimp only at hcL hble
    have hb01 := bv32_eq01_of_le1 hble
    let keep := (carry == 0#32 && b == 1#32)
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hmidChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x64 ∧ st.ms.data.dmem = dm2 ∧ st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .t0 = (if keep then BitVec.allOnes 32 else 0#32) ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr2 ++ [0x063e#32, 0x0640#32, 0x0644#32]) ?_) ?_
    · unfold csubNMidBody
      refine sl_lw_at (v := carry) (by rw [hsp2]; rfl)
        (by dsimp only [Fsub, sp0] at hmem2 ⊢; ecancel)
        (isAligned_w32_add hsp0Al 40 (by decide)) fun r3 hr3 => ?_
      refine sl_sub (v := carry - b) (by rw [hr3]; rget_simp; rw [ht0_2]) fun r4 hr4 => ?_
      refine sl_srai (by decide) (v := if keep then BitVec.allOnes 32 else 0#32)
        (by rw [hr4]; rget_simp; exact csub_mask_sshift carry b hc hb01) fun r5 hr5 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hr5, hr4, hr3]; rget_simp; exact hsp2), (by rw [hr5]; rget_simp),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩ ⟨rfl, rfl, hsp3, ht0_3, htr3⟩
      refine eventually_trans _ _ _ _
        (csnFin_ct (savedA1 := carry) keep hsp0Al hvAl hraEven hxL hcL rf3 dm3 cs3 tr3 hsp3 ht0_3
          (R := WordsAt 0x0a90#32 constNWords ⋆ R)
          (by dsimp only [Fsub, sp0] at hmem2 ⊢; ecancel)) ?_
      rintro stF ⟨hpcF, hmemF, ha0F, hspF, hraF, htrF⟩
      have hspec := csubN_eval_eq hxL hc hlt
      rw [hsubEq] at hspec
      refine .done _ ⟨hpcF, ⟨if keep then xs else cand, cand, hspec.2, hcL, hspec.1,
        by rw [← h32, ← h36, ← h40]; ecancel⟩, ha0F, h48 ▸ hspF, hraF,
        by dsimp only at htrF htr3 htr2 htr1 ⊢
           rw [htrF, htr3, htr2, fetchPcsOfLeak_append, htr1]
           simp only [fetchPcsOfLeak, csubNPcs, List.append_assoc, List.cons_append,
             List.nil_append]; rfl⟩

/-- **`csub_n0` (`0x0628`) Exact CT & Separation Spec (`carry = 0`).** -/
theorem csubN0_ct {sp valPtr ra : BitVec 32} {xs oldCand : List (BitVec 32)}
    {oRa oA0 oA1 : BitVec 32} {R : Mem 32 → Prop}
    (hspAl : isAligned .W32 sp = true) (hvAl : isAligned .W32 valPtr = true)
    (hraEven : ra.getLsbD 0 = false) (hxL : xs.length = 8) (hoL : oldCand.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (hsp : rf0.get .sp = sp) (ha0 : rf0.get .a0 = valPtr) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ (res cand : List (BitVec 32)), res.length = 8 ∧ cand.length = 8 ∧
          evalWords32 res = csubN (evalWords32 xs) ∧
          (st.ms.data.dmem =⋆ WordsAt valPtr res ⋆ WordsAt 0x0a90#32 constNWords ⋆
            WordsAt (sp - 48#32) cand ⋆
            Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
            Eq ((UInt32.ofBitVec valPtr).At (sp - 12#32)) ⋆
            Eq ((UInt32.ofBitVec 0#32).At (sp - 8#32)) ⋆ R)) ∧
        st.ms.data.regs.get .a0 = valPtr ∧
        st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ csubN0Pcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x44⟩, tr0⟩ := by
  have hliChk := checkStraightLineBlock_of_halfStream (h0 := 34) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCsub0) (mid := [(2, ⟨.ADDI .a1 .x0 (.int64 0)⟩)])
      (by simpa [preCsub0, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hliChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x46 ∧ st.ms.data.dmem = dm0 ∧ st.ms.data.regs.get .sp = sp ∧
      st.ms.data.regs.get .a0 = valPtr ∧ st.ms.data.regs.get .a1 = 0#32 ∧
      st.ms.data.regs.get .ra = ra ∧ fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ [0x0628#32])
    ?_) ?_
  · refine sl_addi (v := 0#32) rfl fun r1 hr1 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl,
      (by rw [hr1]; rget_simp; exact hsp), (by rw [hr1]; rget_simp; exact ha0),
      (by rw [hr1]; rget_simp), (by rw [hr1]; rget_simp; exact hra),
      by rw [fetchPcsOfLeak_append]; simp only [fetchPcsOfLeak]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, rfl, hsp1, ha0_1, ha1_1, hra_1, htr1⟩
    have hlt2n : evalWords32 xs + (0#32 : BitVec 32).toNat * 2 ^ 256 < 2 * n256 := by
      simpa using Nat.lt_trans (evalWords32_8_lt hxL) pow256_lt_two_n256
    refine eventually_trans _ _ _ _
      (csubN_ct hspAl hvAl hraEven hxL hoL (Or.inl rfl) hlt2n rf1 dm1 cs1 tr1
        hsp1 ha0_1 ha1_1 hra_1 hmem) ?_
    rintro stF ⟨hpcF, ⟨res, cand, hrl, hcl, hre, hrm⟩, ha0F, hspF, hraF, htrF⟩
    exact .done _ ⟨hpcF, ⟨res, cand, hrl, hcl, by simpa using hre, hrm⟩, ha0F, hspF, hraF, by
      dsimp only at htrF htr1 ⊢; rw [htrF, htr1]
      simp only [csubN0Pcs, List.append_assoc, List.cons_append, List.nil_append]⟩

/-! ## 4. `cneg_n` (`0x0658`) & `add_mod_n` (`0x0674`) CT Specs -/

/-- **`cneg_n` (`0x0658`) Exact CT & Separation Spec (`neg ? n256 - x : x`).** -/
theorem cnegN_ct {sp valPtr ra : BitVec 32} {xs oldCand : List (BitVec 32)}
    {oRa oA0 oA1 : BitVec 32} {R : Mem 32 → Prop} (neg : Bool)
    (hspAl : isAligned .W32 sp = true) (hvAl : isAligned .W32 valPtr = true)
    (hraEven : ra.getLsbD 0 = false) (hxL : xs.length = 8) (hoL : oldCand.length = 8)
    (hlt : evalWords32 xs < n256)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (hsp : rf0.get .sp = sp) (ha0 : rf0.get .a0 = valPtr)
    (ha1 : rf0.get .a1 = if neg then BitVec.allOnes 32 else 0#32) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ (res cand : List (BitVec 32)), res.length = 8 ∧ cand.length = 8 ∧
          evalWords32 res = (if neg then n256 - evalWords32 xs else evalWords32 xs) ∧
          (st.ms.data.dmem =⋆ WordsAt valPtr res ⋆ WordsAt 0x0a90#32 constNWords ⋆
            WordsAt (sp - 48#32) cand ⋆
            Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
            Eq ((UInt32.ofBitVec valPtr).At (sp - 12#32)) ⋆
            Eq ((UInt32.ofBitVec (if neg then BitVec.allOnes 32 else 0#32)).At (sp - 8#32)) ⋆ R)) ∧
        st.ms.data.regs.get .a0 = valPtr ∧
        st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ cnegNPcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x74⟩, tr0⟩ := by
  have hpreChk := checkStraightLineBlock_of_halfStream (h0 := 58) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCneg) (mid := cnegNPreBody)
      (by simpa [preCneg, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hjalSub := fetchDecode_of_halfStream_single (h0 := 67) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCneg ++ cnegNPreBody) (mid := [(2, ⟨.JAL .ra (.int64 (-134))⟩)])
      (by simpa [preCneg, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hmidChk := checkStraightLineBlock_of_halfStream (h0 := 68) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCneg ++ cnegNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-134))⟩)])
      (mid := cnegNMidBody)
      (by simpa [preCneg, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hjFin := fetchDecode_of_halfStream_single (h0 := 71) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preCneg ++ cnegNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-134))⟩)] ++
        cnegNMidBody) (mid := [(2, ⟨.JAL .x0 (.int64 (-42))⟩)])
      (by simpa [preCneg, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  let sp0 := sp - 48#32
  let negMask : BitVec 32 := if neg then BitVec.allOnes 32 else 0#32
  have ⟨hsp0Eq, hsp0Al, h32, h36, h40, h48⟩ := sp48_props hspAl
  rw [← h32, ← h36, ← h40] at hmem
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hpreChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x86 ∧
      (st.ms.data.dmem =⋆ WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
        WordsAt sp0 oldCand ⋆ Eq ((UInt32.ofBitVec ra).At (sp0 + 32#32)) ⋆
        Eq ((UInt32.ofBitVec valPtr).At (sp0 + 36#32)) ⋆
        Eq ((UInt32.ofBitVec negMask).At (sp0 + 40#32)) ⋆ R) ∧
      st.ms.data.regs.get .sp = sp0 ∧ st.ms.data.regs.get .a0 = sp0 ∧
      st.ms.data.regs.get .a1 = 0x0a90#32 ∧ st.ms.data.regs.get .a2 = valPtr ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
        [0x0658#32, 0x065a#32, 0x065c#32, 0x065e#32, 0x0660#32, 0x0662#32, 0x0664#32,
          0x0666#32]) ?_) ?_
  · unfold cnegNPreBody
    refine sl_addi (v := sp0) (by rw [hsp]; exact hsp0Eq) fun r1 hr1 => ?_
    refine sl_sw_at (old := oRa) (v := ra) (by rw [hr1]; rget_simp; rfl)
      (by rw [hr1]; rget_simp; exact hra) (by ecancel) (isAligned_w32_add hsp0Al 32 (by decide))
      fun d1 hd1 => ?_
    refine sl_sw_at (old := oA0) (v := valPtr) (by rw [hr1]; rget_simp; rfl)
      (by rw [hr1]; rget_simp; exact ha0) (by ecancel) (isAligned_w32_add hsp0Al 36 (by decide))
      fun d2 hd2 => ?_
    refine sl_sw_at (old := oA1) (v := negMask) (by rw [hr1]; rget_simp; rfl)
      (by rw [hr1]; rget_simp; exact ha1) (by ecancel) (isAligned_w32_add hsp0Al 40 (by decide))
      fun d3 hd3 => ?_
    refine sl_add (v := valPtr) (by rw [hr1]; rget_simp; exact ha0) fun r2 hr2 => ?_
    refine sl_add (v := sp0) (by rw [hr2, hr1]; rget_simp) fun r3 hr3 => ?_
    refine sl_lui (v := 0x1000#32) rfl fun r4 hr4 => ?_
    refine sl_addi (v := 0x0a90#32) (by rw [hr4]; rget_simp; decide) fun r5 hr5 => ?_
    refine execStraightLineCT_nil ⟨rfl, (by dsimp only [sp0, negMask] at hd3 ⊢; ecancel),
      (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp), (by rw [hr5, hr4, hr3]; rget_simp),
      (by rw [hr5]; rget_simp), (by rw [hr5, hr4, hr3, hr2]; rget_simp),
      by repeat rw [fetchPcsOfLeak_append]
         simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, hmem1, hsp1, ha0_1, ha1_1, ha2_1, htr1⟩
    refine byteStepCT_jal_step hjalSub (tgtOff := 0) (by decide) (by decide) ?_
    let Fsub := WordsAt valPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      Eq ((UInt32.ofBitVec ra).At (sp0 + 32#32)) ⋆ Eq ((UInt32.ofBitVec valPtr).At (sp0 + 36#32)) ⋆
      Eq ((UInt32.ofBitVec negMask).At (sp0 + 40#32)) ⋆ R
    refine eventually_trans _ _ _ _
      (sub8Buf_ct (a := 0x0a90#32) (F := Fsub) hsp0Al (by decide) hvAl (ra := 0x066c#32) (by decide)
        hoL constNWords_length hxL
        (rf1.set .ra (0x05e4#32 + BitVec.ofNat 32 (0x86 + 2))) dm1 cs1 _
        (by rget_simp; exact ha0_1) (by rget_simp; exact ha1_1)
        (by rget_simp; exact ha2_1) (by rget_simp; decide)
        (by dsimp only [Fsub, sp0] at hmem1 ⊢; ecancel) ⟨_, by dsimp only [Fsub]; ecancel⟩
        ⟨_, by dsimp only [Fsub]; ecancel⟩) ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩ ⟨hpc2, hmem2, _, hsp2, _, htr2⟩
    have hpc2' : pc2 = pcAt 0x05e4#32 0x88 := hpc2
    subst hpc2'
    rw [RegFile.get_set_of_ne _ (by decide), hsp1] at hsp2
    rcases hsubEq : feSub8Words constNWords xs 0#32 with ⟨cand, b⟩
    rw [hsubEq] at hmem2
    dsimp only at hmem2
    have ⟨hcL, _, _⟩ := feSub8Words_spec constNWords xs 0#32 constNWords_length hxL (by decide)
    rw [hsubEq] at hcL
    have hxor : negMask ^^^ (-1 : Int64).toBitVec.setWidth 32 =
        if !neg then BitVec.allOnes 32 else 0#32 := by cases neg <;> decide
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hmidChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x8e ∧ st.ms.data.dmem = dm2 ∧ st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .t0 = (if !neg then BitVec.allOnes 32 else 0#32) ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr2 ++ [0x066c#32, 0x066e#32]) ?_) ?_
    · unfold cnegNMidBody
      refine sl_lw_at (v := negMask) (by rw [hsp2]; rfl)
        (by dsimp only [Fsub, sp0] at hmem2 ⊢; ecancel)
        (isAligned_w32_add hsp0Al 40 (by decide)) fun r3 hr3 => ?_
      refine sl_xori (v := if !neg then BitVec.allOnes 32 else 0#32)
        (by rw [hr3]; rget_simp; exact hxor) fun r4 hr4 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hr4, hr3]; rget_simp; exact hsp2), (by rw [hr4]; rget_simp),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩ ⟨rfl, rfl, hsp3, ht0_3, htr3⟩
      refine byteStepCT_jal_step hjFin (tgtOff := 0x64) (by decide) (by decide) ?_
      rw [RegFile.set_x0]
      refine eventually_trans _ _ _ _
        (csnFin_ct (savedA1 := negMask) (!neg) hsp0Al hvAl hraEven hxL hcL rf3 dm3 cs3 _ hsp3 ht0_3
          (R := WordsAt 0x0a90#32 constNWords ⋆ R)
          (by dsimp only [Fsub, sp0] at hmem2 ⊢; ecancel)) ?_
      rintro stF ⟨hpcF, hmemF, ha0F, hspF, hraF, htrF⟩
      have hspec := cnegN_eval_eq neg hxL hlt
      rw [hsubEq] at hspec
      refine .done _ ⟨hpcF, ⟨if !neg then xs else cand, cand, hspec.2, hcL, hspec.1,
        by rw [← h32, ← h36, ← h40]; dsimp only [sp0, negMask] at hmemF ⊢; ecancel⟩,
        ha0F, h48 ▸ hspF, hraF,
        by dsimp only at htrF htr3 htr2 htr1 ⊢
           rw [htrF, fetchPcsOfLeak_append, htr3, htr2, fetchPcsOfLeak_append, htr1]
           simp only [fetchPcsOfLeak, cnegNPcs, List.append_assoc, List.cons_append,
             List.nil_append]; rfl⟩

/-- **`add_mod_n` (`0x0674`) Inductive Loop (`a0 = a2` or disjoint, `a1` disjoint).** -/
private theorem addModNLoop_ct (n : Nat) (hn : 1 ≤ n ∧ n ≤ 8) :
    ∀ {o a b cIn : BitVec 32} {oldWs xs ys : List (BitVec 32)} {F : Mem 32 → Prop},
      isAligned .W32 o = true → isAligned .W32 a = true → isAligned .W32 b = true →
      oldWs.length = n → xs.length = n → ys.length = n →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .t2 = o → rf0.get .a1 = a → rf0.get .a2 = b →
      rf0.get .a5 = BitVec.ofNat 32 n → rf0.get .t0 = cIn →
      (dm0 =⋆ WordsAt o oldWs ⋆ F) → (∃ Rx, F = WordsAt a xs ⋆ Rx) →
      ((b = o ∧ ys = oldWs) ∨ ∃ Ry, F = WordsAt b ys ⋆ Ry) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
        (fun st =>
          st.ms.pc = pcAt 0x05e4#32 0xb6 ∧
          (st.ms.data.dmem =⋆ WordsAt o (feAdd8Words xs ys cIn).1 ⋆ F) ∧
          st.ms.data.regs.get .t0 = (feAdd8Words xs ys cIn).2 ∧
          st.ms.data.regs.get .a0 = rf0.get .a0 ∧ st.ms.data.regs.get .sp = rf0.get .sp ∧
          st.ms.data.regs.get .ra = rf0.get .ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ addModNLoopPcs n)
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x96⟩, tr0⟩ := by
  have hloopChk := checkStraightLineBlock_of_halfStream (h0 := 75) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preAddInit ++ addModNInitBody) (mid := addModNLoopBody)
      (by simpa [preAddInit, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hbneFd := fetchDecode_of_halfStream_single (h0 := 90) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preAddInit ++ addModNInitBody ++ addModNLoopBody)
      (mid := [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩)])
      (by simpa [preAddInit, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  induction n with
  | zero => omega
  | succ k ih =>
    intro o a b cIn oldWs xs ys F hoAl haAl hbAl hoL hxL hyL rf0 dm0 csrs0 tr0
      ht2 ha1 ha2 ha5 ht0 hmem ⟨Rx, hRx⟩ hyAli
    cases oldWs with | nil => simp at hoL | cons w0 wRest =>
    cases xs with | nil => simp at hxL | cons x0 xRest =>
    cases ys with | nil => simp at hyL | cons y0 yRest =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hoL hxL hyL
    dsimp only [WordsAt] at hmem
    have ⟨R1, hx0M⟩ : ∃ R1, dm0 =⋆ Eq ((UInt32.ofBitVec x0).At a) ⋆ R1 := by
      rw [hRx] at hmem
      dsimp only [WordsAt] at hmem
      exact ⟨_, by ecancel⟩
    have ⟨R2, hy0M⟩ : ∃ R2, dm0 =⋆ Eq ((UInt32.ofBitVec y0).At b) ⋆ R2 := by
      rcases hyAli with ⟨hbEq, hyl⟩ | ⟨Ry, hRy⟩
      · cases hyl
        rw [hbEq]
        exact ⟨_, by ecancel⟩
      · rw [hRy] at hmem
        dsimp only [WordsAt] at hmem
        exact ⟨_, by ecancel⟩
    rcases hp0 : feAddLimb x0 y0 cIn with ⟨p01, p02⟩
    let bc := y0 + cIn
    let c1 : BitVec 32 := if bc.ult cIn then 1#32 else 0#32
    let c2 : BitVec 32 := if (x0 + bc).ult bc then 1#32 else 0#32
    have hp0E : x0 + bc = p01 ∧ c2 + c1 = p02 := by
      dsimp only [feAddLimb] at hp0
      exact ⟨(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2⟩
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hloopChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0xb4 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p01).At o) ⋆ WordsAt (o + 4#32) wRest ⋆ F) ∧
        st.ms.data.regs.get .t2 = o + 4#32 ∧ st.ms.data.regs.get .a1 = a + 4#32 ∧
        st.ms.data.regs.get .a2 = b + 4#32 ∧ st.ms.data.regs.get .a5 = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .t0 = p02 ∧ st.ms.data.regs.get .a0 = rf0.get .a0 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = rf0.get .ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
          [ 0x067a#32, 0x067c#32, 0x067e#32, 0x0680#32, 0x0684#32, 0x0686#32
          , 0x068a#32, 0x068c#32, 0x0690#32, 0x0692#32, 0x0694#32, 0x0696#32 ]) ?_) ?_
    · unfold addModNLoopBody
      refine sl_lw_at (by rw [ha1]; exact BitVec.add_zero _) hx0M haAl fun r1 hr1 => ?_
      refine sl_lw_at (by rw [hr1]; rget_simp; rw [ha2]; exact BitVec.add_zero _) hy0M hbAl
        fun r2 hr2 => ?_
      refine sl_add (v := bc) (by rw [hr2, hr1]; rget_simp; rw [ht0]) fun r3 hr3 => ?_
      refine sl_sltu (v := c1) (by rw [hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r4 hr4 => ?_
      refine sl_add (v := p01) (by rw [hr4, hr3, hr2, hr1]; rget_simp; exact hp0E.1)
        fun r5 hr5 => ?_
      refine sl_sltu (v := c2) (by rw [hr5, hr4, hr3]; rget_simp; rw [← hp0E.1]) fun r6 hr6 => ?_
      refine sl_add (v := p02) (by rw [hr6, hr5, hr4]; rget_simp; exact hp0E.2) fun r7 hr7 => ?_
      refine sl_sw_at (old := w0) (v := p01) (R := WordsAt (o + 4#32) wRest ⋆ F)
        (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ht2]; exact BitVec.add_zero _)
        (by rw [hr7, hr6, hr5]; rget_simp) (by ecancel) hoAl fun d1 hd1 => ?_
      have hpr7 : r7.get .t2 = o ∧ r7.get .a1 = a ∧ r7.get .a2 = b ∧
          r7.get .a5 = BitVec.ofNat 32 (k + 1) ∧ r7.get .t0 = p02 ∧
          r7.get .a0 = rf0.get .a0 ∧ r7.get .sp = rf0.get .sp ∧ r7.get .ra = rf0.get .ra := by
        rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]
        rget_simp
        exact ⟨ht2, ha1, ha2, ha5, trivial, trivial, trivial, trivial⟩
      clear hr1 hr2 hr3 hr4 hr5 hr6 hr7
      refine sl_addi (v := a + 4#32) (by rw [hpr7.2.1]; rfl) fun r8 hr8 => ?_
      refine sl_addi (v := b + 4#32) (by rw [hr8]; rget_simp; rw [hpr7.2.2.1]; rfl)
        fun r9 hr9 => ?_
      refine sl_addi (v := o + 4#32) (by rw [hr9, hr8]; rget_simp; rw [hpr7.1]; rfl)
        fun r10 hr10 => ?_
      refine sl_addi (v := BitVec.ofNat 32 k)
        (by rw [hr10, hr9, hr8]; rget_simp; rw [hpr7.2.2.2.1]; exact bv32_add_neg1_succ' k)
        fun r11 hr11 => ?_
      refine execStraightLineCT_nil ⟨rfl, (by ecancel),
        (by rw [hr11, hr10]; rget_simp), (by rw [hr11, hr10, hr9, hr8]; rget_simp),
        (by rw [hr11, hr10, hr9]; rget_simp), (by rw [hr11]; rget_simp),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp; exact hpr7.2.2.2.2.1),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp; exact hpr7.2.2.2.2.2.1),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp; exact hpr7.2.2.2.2.2.2.1),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp; exact hpr7.2.2.2.2.2.2.2),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨rfl, hd1, ht2_1, ha1_1, ha2_1, ha5_1, ht0_1, ha0_1, hsp_1, hra_1, htr1⟩
      refine byteStepCT_bne_step hbneFd (tgtOff := 0x96) (by decide) (by decide) ?_
      dsimp only [feAdd8Words]
      rw [hp0]
      cases k with
      | zero =>
        rw [show (rf1.get .a5 != rf1.get .x0) = false by rw [ha5_1, RegFile.get_x0]; rfl]
        cases wRest with | cons _ _ => simp at hoL | nil =>
        cases xRest with | cons _ _ => simp at hxL | nil =>
        cases yRest with | cons _ _ => simp at hyL | nil =>
        refine .done _ ⟨rfl, (by dsimp only [feAdd8Words, WordsAt]; ecancel), ht0_1, ha0_1,
          hsp_1, hra_1,
          by dsimp only at htr1 ⊢; rw [fetchPcsOfLeak_append, htr1]
             simp only [fetchPcsOfLeak, addModNLoopPcs, List.append_assoc, List.cons_append,
               List.nil_append]; rfl⟩
      | succ m =>
        have hne := bv32_ofNat_ne_zero'' (Nat.succ_pos m)
          (Nat.lt_of_le_of_lt (Nat.le_of_lt hn.2) (by decide))
        rw [show (rf1.get .a5 != rf1.get .x0) = true by
          rw [ha5_1, RegFile.get_x0]; simp [bne_iff_ne, hne]]
        let F' := Eq ((UInt32.ofBitVec p01).At o) ⋆ F
        have hyAli' : (b + 4#32 = o + 4#32 ∧ yRest = wRest) ∨ ∃ Ry, F' = WordsAt (b + 4#32) yRest ⋆
            Ry := by
          rcases hyAli with ⟨hbEq, hyl⟩ | ⟨Ry, hRy⟩
          · cases hyl
            exact Or.inl ⟨congrArg (· + 4#32) hbEq, rfl⟩
          · exact Or.inr ⟨Eq ((UInt32.ofBitVec p01).At o) ⋆ Eq ((UInt32.ofBitVec y0).At b) ⋆ Ry,
              by dsimp only [F']; rw [hRy]; dsimp only [WordsAt]; ecancel⟩
        refine eventually_trans _ _ _ _
          (ih (by omega) (F := F')
            (isAligned_w32_add hoAl 4 (by decide)) (isAligned_w32_add haAl 4 (by decide))
            (isAligned_w32_add hbAl 4 (by decide)) hoL hxL hyL rf1 dm1 cs1 _
            ht2_1 ha1_1 ha2_1 ha5_1 ht0_1 (by dsimp only [F']; ecancel)
            ⟨Eq ((UInt32.ofBitVec p01).At o) ⋆ Eq ((UInt32.ofBitVec x0).At a) ⋆ Rx,
              by dsimp only [F']; rw [hRx]; dsimp only [WordsAt]; ecancel⟩ hyAli') ?_
        rintro stF ⟨hpcF, hmemF, ht0F, ha0F, hspF, hraF, htrF⟩
        exact .done _ ⟨hpcF, (by dsimp only [F', WordsAt] at hmemF ⊢; ecancel), ht0F,
          ha0_1 ▸ ha0F, hsp_1 ▸ hspF, hra_1 ▸ hraF,
          by rw [htrF, fetchPcsOfLeak_append, htr1]
             simp only [fetchPcsOfLeak, addModNLoopPcs, List.append_assoc, List.cons_append,
               List.nil_append]; rfl⟩

/-- **`add_mod_n` (`0x0674`) Exact CT & Separation Spec (`(x + y) % n256`).** -/
theorem addModN_ct {sp outPtr xPtr yPtr ra : BitVec 32}
    {oldWs xs ys oldCand : List (BitVec 32)} {oRa oA0 oA1 : BitVec 32} {R : Mem 32 → Prop}
    (hspAl : isAligned .W32 sp = true) (hoAl : isAligned .W32 outPtr = true)
    (hxAl : isAligned .W32 xPtr = true) (hyAl : isAligned .W32 yPtr = true)
    (hraEven : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 8) (hxL : xs.length = 8) (hyL : ys.length = 8) (hcL : oldCand.length = 8)
    (hsumLt : evalWords32 xs + evalWords32 ys < 2 * n256)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (hsp : rf0.get .sp = sp) (ha0 : rf0.get .a0 = outPtr)
    (ha1 : rf0.get .a1 = xPtr) (ha2 : rf0.get .a2 = yPtr) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt outPtr oldWs ⋆ WordsAt xPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
      WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R)
    (hyAli : (yPtr = outPtr ∧ ys = oldWs) ∨ ∃ Ry, R = WordsAt yPtr ys ⋆ Ry) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (∃ (res cand : List (BitVec 32)) (cOut : BitVec 32), res.length = 8 ∧ cand.length = 8 ∧
          evalWords32 res = (evalWords32 xs + evalWords32 ys) % n256 ∧
          (st.ms.data.dmem =⋆ WordsAt outPtr res ⋆ WordsAt xPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆
            WordsAt (sp - 48#32) cand ⋆
            Eq ((UInt32.ofBitVec ra).At (sp - 16#32)) ⋆
            Eq ((UInt32.ofBitVec outPtr).At (sp - 12#32)) ⋆
            Eq ((UInt32.ofBitVec cOut).At (sp - 8#32)) ⋆ R)) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ addModNPcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x90⟩, tr0⟩ := by
  have hinitChk := checkStraightLineBlock_of_halfStream (h0 := 72) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preAddInit) (mid := addModNInitBody)
      (by simpa [preAddInit, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hmvChk := checkStraightLineBlock_of_halfStream (h0 := 91) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preAddInit ++ addModNInitBody ++ addModNLoopBody ++
      [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩)]) (mid := [(2, ⟨.ADD .a1 .x0 .t0⟩)])
      (by simpa [preAddInit, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hjCsub := fetchDecode_of_halfStream_single (h0 := 92) c2ModN_fit' (by decide)
    (c2ModN_slice (pre := preAddInit ++ addModNInitBody ++ addModNLoopBody ++
      [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.ADD .a1 .x0 .t0⟩)])
      (mid := [(2, ⟨.JAL .x0 (.int64 (-114))⟩)])
      (by simpa [preAddInit, List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hinitChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x96 ∧ st.ms.data.dmem = dm0 ∧
      st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .t2 = outPtr ∧
      st.ms.data.regs.get .a1 = xPtr ∧ st.ms.data.regs.get .a2 = yPtr ∧
      st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .a5 = 8#32 ∧
      st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .ra = ra ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ [0x0674#32, 0x0676#32, 0x0678#32]) ?_) ?_
  · unfold addModNInitBody
    refine sl_add (v :=
      outPtr) (by rw [RegFile.get_x0, BitVec.zero_add]; exact ha0) fun r1 hr1 => ?_
    refine sl_addi (v := 0#32) (by rw [hr1]; rget_simp; rfl) fun r2 hr2 => ?_
    refine sl_addi (v := 8#32) (by rw [hr2, hr1]; rget_simp; rfl) fun r3 hr3 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl,
      (by rw [hr3, hr2, hr1]; rget_simp; exact ha0), (by rw [hr3, hr2, hr1]; rget_simp),
      (by rw [hr3, hr2, hr1]; rget_simp; exact ha1), (by rw [hr3, hr2, hr1]; rget_simp; exact ha2),
      (by rw [hr3, hr2]; rget_simp), (by rw [hr3]; rget_simp),
      (by rw [hr3, hr2, hr1]; rget_simp; exact hsp), (by rw [hr3, hr2, hr1]; rget_simp; exact hra),
      by repeat rw [fetchPcsOfLeak_append]
         simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
      ⟨rfl, rfl, ha0_1, ht2_1, ha1_1, ha2_1, ht0_1, ha5_1, hsp_1, hra_1, htr1⟩
    let Fadd := WordsAt xPtr xs ⋆ WordsAt 0x0a90#32 constNWords ⋆ WordsAt (sp - 48#32) oldCand ⋆
      Eq ((UInt32.ofBitVec oRa).At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec oA0).At (sp - 12#32)) ⋆
      Eq ((UInt32.ofBitVec oA1).At (sp - 8#32)) ⋆ R
    have hyF : (yPtr = outPtr ∧ ys = oldWs) ∨ ∃ Ry, Fadd = WordsAt yPtr ys ⋆ Ry := by
      rcases hyAli with h | ⟨Ry, hR⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, by dsimp only [Fadd]; rw [hR]; ecancel⟩
    refine eventually_trans _ _ _ _
      (addModNLoop_ct 8 ⟨by decide, by decide⟩ (F := Fadd) hoAl hxAl hyAl hoL hxL hyL
        rf1 dm1 cs1 tr1 ht2_1 ha1_1 ha2_1 ha5_1 ht0_1 (by dsimp only [Fadd]; ecancel)
        ⟨_, by dsimp only [Fadd]; ecancel⟩ hyF) ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩ ⟨rfl, hmem2, ht0_2, ha0_2, hsp_2, hra_2, htr2⟩
    rcases haddEq : feAdd8Words xs ys 0#32 with ⟨us, cOut⟩
    rw [haddEq] at hmem2 ht0_2
    have ⟨huL, hcle, heval⟩ := feAdd8Words_spec xs ys 0#32 hxL hyL (by decide)
    rw [haddEq] at huL hcle heval
    dsimp only at huL hcle heval
    have hc01 := bv32_eq01_of_le1 hcle
    have hsumEq : evalWords32 us + cOut.toNat * 2 ^ 256 = evalWords32 xs + evalWords32 ys := by
      have : evalWords32 us + 2 ^ 256 * cOut.toNat = evalWords32 xs + evalWords32 ys := by
        simpa using heval
      omega
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hmvChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0xb8 ∧ st.ms.data.dmem = dm2 ∧ st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .a0 = outPtr ∧ st.ms.data.regs.get .a1 = cOut ∧
        st.ms.data.regs.get .ra = ra ∧ fetchPcsOfLeak st.leak = fetchPcsOfLeak tr2 ++ [0x069a#32])
      ?_) ?_
    · refine sl_add (v := cOut) (by rw [RegFile.get_x0, BitVec.zero_add]; exact ht0_2)
        fun r3 hr3 => ?_
      refine execStraightLineCT_nil ⟨rfl, rfl,
        (by rw [hr3]; rget_simp; exact hsp_1 ▸ hsp_2),
        (by rw [hr3]; rget_simp; exact ha0_1 ▸ ha0_2), (by rw [hr3]; rget_simp),
        (by rw [hr3]; rget_simp; exact hra_1 ▸ hra_2),
        by rw [fetchPcsOfLeak_append]; simp only [fetchPcsOfLeak]; rfl⟩
    · rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩ ⟨rfl, rfl, hsp3, ha0_3, ha1_3, hra_3, htr3⟩
      refine byteStepCT_jal_step hjCsub (tgtOff := 0x46) (by decide) (by decide) ?_
      rw [RegFile.set_x0]
      refine eventually_trans _ _ _ _
        (csubN_ct hspAl hoAl hraEven huL hcL hc01 (hsumEq ▸ hsumLt) rf3 dm3 cs3 _
          hsp3 ha0_3 ha1_3 hra_3 (R := WordsAt xPtr xs ⋆ R)
          (by dsimp only [Fadd] at hmem2; ecancel)) ?_
      rintro stF ⟨hpcF, ⟨res, cand, hrl, hcl, hre, hrm⟩, ha0F, hspF, hraF, htrF⟩
      exact .done _ ⟨hpcF, ⟨res, cand, cOut, hrl, hcl,
        by rw [hre, hsumEq, (csubN_spec hsumLt).1], by ecancel⟩, ha0F, hspF, hraF,
        by dsimp only at htrF htr3 htr2 htr1 ⊢
           rw [htrF, fetchPcsOfLeak_append, htr3, htr2, htr1]
           simp only [fetchPcsOfLeak, addModNPcs, List.append_assoc, List.cons_append,
             List.nil_append]; rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
