/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.MainPre

/-!
# `main` Scalars, Shamir's Trick Loop, & `cmp_x_coordinate` (`Verify1Bio.MainLoop`)

Symbolic verification over `Eventually verifyStep` of:
1. `main_scalars_spec` (`0xa7a..0xad4`): `z mod n256`, `beeu_inv_n`, `fe_mul_mod_n` × 3
   (`s_inv_mont`, `u1`, `u2`), `make_x3` × 2 (`x3_1`, `x3_2`), `zero_w(R)`, `flagW ← 256`.
2. `main_shamir_loop_spec` (`0xad4..0xb26`): 257-step Joye-Yen NAF Shamir's trick loop
   computing `shamirAffLoop u1 u2 G_aff Q 257 .inf`.
3. `main_cmpx_spec` (`0xb26..0xb8e`): `fe_freeze(Z, X)` + `prog_cmpx` checking `rx % n256 = r`.
4. `main_pure_spec` (`0x9fe..0xb8e`): complete pure-computation equivalence to
   `BoringSsl.Ref.ecdsaP256VerifyFixed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Modular Arithmetic & Workspace Framing Helpers -/

private def n256RInv : Nat :=
  0x60d066334905c1e907f8b6041e607725badef3e243566fafce1bc8f79c197c79

private theorem pow256_mul_n256RInv : (2 ^ 256 * n256RInv) % n256 = 1 := by decide

private theorem mod_n256_cancel_pow256 {a b : Nat}
    (h : (a * 2 ^ 256) % n256 = (b * 2 ^ 256) % n256) : a % n256 = b % n256 := by
  have h1 : ((a * 2 ^ 256) % n256 * n256RInv) % n256 =
      ((b * 2 ^ 256) % n256 * n256RInv) % n256 := by rw [h]
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_assoc,
    Nat.mul_mod a (2 ^ 256 * n256RInv), Nat.mul_mod b (2 ^ 256 * n256RInv),
    pow256_mul_n256RInv, Nat.mul_one, Nat.mul_one, Nat.mod_mod, Nat.mod_mod] at h1
  exact h1

private theorem n256_lt_pow256' : n256 < 2 ^ 256 := by decide
private theorem pow256_lt_2n256 : 2 ^ 256 < 2 * n256 := by decide
private theorem p256_lt_2n256 : p256 < 2 * n256 := by decide

private theorem setFlag_mem {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop}
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    dm =⋆ WordsAt 0x0ffc#32 [flagW] ⋆
      (WordsAt 0x0d80#32 calStk ⋆ (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))))) := by
  unfold MainMem at hm
  have h1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0ffc#32 [flagW]) R
  have h2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0ff8#32 [startCyc] ⋆ R)
  have h3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R))
  have h4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))
  have h5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))
  have h6 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))))
  have h7 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
      (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))))
  rw [h1, h2, h3, h4, h5, h6, h7] at hm
  exact hm

private theorem unSetFlag_mem {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop}
    (hm : dm =⋆ WordsAt 0x0ffc#32 [flagW] ⋆
      (WordsAt 0x0d80#32 calStk ⋆ (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))))))) :
    dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
  unfold MainMem
  have h1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0ffc#32 [flagW]) R
  have h2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0ff8#32 [startCyc] ⋆ R)
  have h3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R))
  have h4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))
  have h5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))
  have h6 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))))
  have h7 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
      (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))))
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact hm

/-! ## 2. Phase 2 (`0xa7a..0xad4`): `z mod n`, BEEU `s⁻¹`, `u1, u2`, `x3_1, x3_2`, Init `R = ∞` -/

private theorem main_scalars_tail_spec {d4 : MachineData 32}
    {cal4 ws wsZ ws2 u1' x31Ws u2' x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {s r z : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcal4L : cal4.length = 28) (hws2L : ws2.length = 96)
    (hu1'L : u1'.length = 8) (hx31L : x31Ws.length = 9)
    (hu2'L : u2'.length = 8) (hx32L : x32Ws.length = 9)
    (hu1'Eq : evalWords32 u1' = ordMul (z % n256) (ordInvChain s))
    (hu2'Eq : evalWords32 u2' = ordMul r (ordInvChain s))
    (hws2_hi : ∀ j, 4 ≤ j → j < 12 → slotWords ws2 j = slotWords wsZ j)
    (hZ9 : slotWords wsZ 9 = slotWords ws 9)
    (hZ10 : slotWords wsZ 10 = slotWords ws 10)
    (hZ11 : slotWords wsZ 11 = slotWords ws 11)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hsp4 : d4.regs.get .x2 = 0x0df0#32)
    (hmem4M : d4.dmem =⋆ MainMem cal4 ws2 u1' x31Ws u2' x32Ws startCyc flagW R)
    (hro4 : HasVerifyRodata d4.dmem) (hF4 : F d4.dmem)
    (hcont : ∀ (d' : MachineData 32) (cal' ws' u1'' x31' u2'' x32' : List (BitVec 32)),
      cal'.length = 28 → ws'.length = 96 →
      u1''.length = 8 → x31'.length = 9 → u2''.length = 8 → x32'.length = 9 →
      evalWords32 u1'' = ordMul (z % n256) (ordInvChain s) →
      evalWords32 x31' = evalWords32 u1'' + evalWords32 u1'' / 2 →
      evalWords32 u2'' = ordMul r (ordInvChain s) →
      evalWords32 x32' = evalWords32 u2'' + evalWords32 u2'' / 2 →
      (jacPtOfSlots ws').onCurve → Slot2Clean ws' →
      jacToAff (jacPtOfSlots ws') = .inf →
      slotWords ws' 9 = slotWords ws 9 →
      slotWords ws' 10 = slotWords ws 10 →
      slotWords ws' 11 = slotWords ws 11 →
      d'.regs.get .x2 = 0x0df0#32 →
      (d'.dmem =⋆ MainMem cal' ws' u1'' x31' u2'' x32' startCyc 256#32 R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0xad4⟩) :
    Eventually verifyStep post ⟨d4, Int64.ofNat 0xaba⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroAll : FramePreserved 0x0d80#32 160 Fro :=
    framePreserved_and hF (framePreserved_rodata (by decide) (by decide))
  have hFroSub : ∀ (base : BitVec 32) (n : Nat),
      0x0d80 ≤ base.toNat → base.toNat + 4 * n ≤ 0x1000 → FramePreserved base n Fro :=
    fun _ _ h1 h2 => framePreserved_main_sub hFroAll h1 h2
  -- 5. `make_x3(sp+416, sp+384)` (`0xaba..0xabe`): `x3_1` at `0x0f90`
  refine verifyStep_aluRun (pc := 0xaba) (n := 2) (pcEnd := 0xabe)
    (ops := [(0xaba, .ADDI .x10 .x2 (.int64 416)), (0xabc, .ADDI .x11 .x2 (.int64 384))])
    (by decide) ?_
  refine verifyStep_jal (pc := 0xabe) (sz := 2) (tgt := 0x854) (rd := .x1) (off := -618)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemX31 : d4.dmem =⋆ WordsAt (0x0df0#32 - 16#32) (cal4.drop 24) ⋆
      (WordsAt 0x0f90#32 x31Ws ⋆
        (WordsAt 0x0d80#32 (cal4.take 24) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
          (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
    have hm := hmem4M
    unfold MainMem at hm
    rw [calStk_split hcal4L 4 (by decide)] at hm
    simp only [show BitVec.ofNat 32 (4 * 4) = 16#32 by decide,
      show 28 - 4 = 24 by decide, Std.ExtHashMap.sep_assoc] at hm
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal4.take 24))
      (WordsAt (0x0df0#32 - 16#32) (cal4.drop 24))
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
        (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1') (WordsAt 0x0f90#32 x31Ws)
      (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
    have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws2) (WordsAt 0x0f90#32 x31Ws)
      (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
    have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal4.take 24))
      (WordsAt 0x0f90#32 x31Ws)
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
        (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
          (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
    rw [c1, c2, c3, c4] at hm
    exact hm
  refine eventually_verifyStep_join (make_x3_spec (retPc := 0xac0) (sp := 0x0df0#32)
    (dst := 0x0f90#32) (src := 0x0f70#32) (uWs := u1') hx31L hu1'L (by simp [hcal4L])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    (hFroSub _ 9 (by decide) (by decide)) (hFroSub _ 4 (by decide) (by decide))
    (by vreg_norm) (by vreg_norm; exact hsp4) (by vreg_norm; rw [hsp4]; decide)
    (by vreg_norm; rw [hsp4]; decide) hmemX31 (mainMem_hasU1 hu1'L hmem4M) ⟨hF4, hro4⟩
    fun d5 stk5 x31' hstk5L hx31'L hx31'Eq hsp5 hmem5 hFro5 => ?_)
  let cal5 := cal4.take 24 ++ stk5
  have hcal5L : cal5.length = 28 := by simp [cal5, hcal4L, hstk5L]
  have hmem5M : d5.dmem =⋆ MainMem cal5 ws2 u1' x31' u2' x32Ws startCyc flagW R := by
    unfold MainMem
    rw [calStk_split hcal5L 4 (by decide)]
    have htk : cal5.take 24 = cal4.take 24 := by
      dsimp only [cal5]; rw [List.take_append_of_le_length (by simp [hcal4L]),
        List.take_of_length_le (by simp [hcal4L])]
    have hdr : cal5.drop 24 = stk5 := by
      dsimp only [cal5]; rw [List.drop_append, List.drop_of_length_le (by simp [hcal4L]),
        List.nil_append, List.length_take_of_le (by omega : 24 ≤ cal4.length),
        Nat.sub_self, List.drop_zero]
    rw [show 28 - 4 = 24 by decide, show BitVec.ofNat 32 (4 * 4) = 16#32 by decide, htk, hdr]
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31')
      (WordsAt 0x0d80#32 (cal4.take 24))
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
        (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
          (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31') (WordsAt 0x0df0#32 ws2)
      (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
    have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31') (WordsAt 0x0f70#32 u1')
      (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
    have c4 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 16#32) stk5)
      (WordsAt 0x0d80#32 (cal4.take 24))
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆
        (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
    rw [c1, c2, c3, c4] at hmem5
    simpa only [Std.ExtHashMap.sep_assoc] using hmem5
  -- 6. `make_x3(sp+484, sp+452)` (`0xac0..0xac4`): `x3_2` at `0x0fd4`
  refine verifyStep_aluRun (pc := 0xac0) (n := 2) (pcEnd := 0xac4)
    (ops := [(0xac0, .ADDI .x10 .x2 (.int64 484)), (0xac2, .ADDI .x11 .x2 (.int64 452))])
    (by decide) ?_
  refine verifyStep_jal (pc := 0xac4) (sz := 2) (tgt := 0x854) (rd := .x1) (off := -624)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemX32 : d5.dmem =⋆ WordsAt (0x0df0#32 - 16#32) (cal5.drop 24) ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0d80#32 (cal5.take 24) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
          (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
    have hm := hmem5M
    unfold MainMem at hm
    rw [calStk_split hcal5L 4 (by decide)] at hm
    simp only [show BitVec.ofNat 32 (4 * 4) = 16#32 by decide,
      show 28 - 4 = 24 by decide, Std.ExtHashMap.sep_assoc] at hm
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal5.take 24))
      (WordsAt (0x0df0#32 - 16#32) (cal5.drop 24))
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆
        (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2') (WordsAt 0x0fd4#32 x32Ws)
      (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))
    have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31') (WordsAt 0x0fd4#32 x32Ws)
      (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
    have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1') (WordsAt 0x0fd4#32 x32Ws)
      (WordsAt 0x0f90#32 x31' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
    have c5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws2) (WordsAt 0x0fd4#32 x32Ws)
      (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
    have c6 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal5.take 24))
      (WordsAt 0x0fd4#32 x32Ws)
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆
        (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
          (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
    rw [c1, c2, c3, c4, c5, c6] at hm
    exact hm
  refine eventually_verifyStep_join (make_x3_spec (retPc := 0xac6) (sp := 0x0df0#32)
    (dst := 0x0fd4#32) (src := 0x0fb4#32) (uWs := u2') hx32L hu2'L (by simp [hcal5L])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    (hFroSub _ 9 (by decide) (by decide)) (hFroSub _ 4 (by decide) (by decide))
    (by vreg_norm) (by vreg_norm; exact hsp5) (by vreg_norm; rw [hsp5]; decide)
    (by vreg_norm; rw [hsp5]; decide) hmemX32 (mainMem_hasU2 hu2'L hmem5M) hFro5
    fun d6 stk6 x32' hstk6L hx32'L hx32'Eq hsp6 hmem6 hFro6 => ?_)
  let cal6 := cal5.take 24 ++ stk6
  have hcal6L : cal6.length = 28 := by simp [cal6, hcal5L, hstk6L]
  have hmem6M : d6.dmem =⋆ MainMem cal6 ws2 u1' x31' u2' x32' startCyc flagW R := by
    unfold MainMem
    rw [calStk_split hcal6L 4 (by decide)]
    have htk : cal6.take 24 = cal5.take 24 := by
      dsimp only [cal6]; rw [List.take_append_of_le_length (by simp [hcal5L]),
        List.take_of_length_le (by simp [hcal5L])]
    have hdr : cal6.drop 24 = stk6 := by
      dsimp only [cal6]; rw [List.drop_append, List.drop_of_length_le (by simp [hcal5L]),
        List.nil_append, List.length_take_of_le (by omega : 24 ≤ cal5.length),
        Nat.sub_self, List.drop_zero]
    rw [show 28 - 4 = 24 by decide, show BitVec.ofNat 32 (4 * 4) = 16#32 by decide, htk, hdr]
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32')
      (WordsAt 0x0d80#32 (cal5.take 24))
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆
        (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
          (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32') (WordsAt 0x0df0#32 ws2)
      (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
    have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32') (WordsAt 0x0f70#32 u1')
      (WordsAt 0x0f90#32 x31' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
        (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
    have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32') (WordsAt 0x0f90#32 x31')
      (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
    have c5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32') (WordsAt 0x0fb4#32 u2')
      (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))
    have c6 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 16#32) stk6)
      (WordsAt 0x0d80#32 (cal5.take 24))
      (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆
        (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32' ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
    rw [c1, c2, c3, c4, c5, c6] at hmem6
    simpa only [Std.ExtHashMap.sep_assoc] using hmem6
  -- 7. `zero_w(sp, 24)` + `sw 256, 524(sp)` (`0xac6..0xad0`)
  refine verifyStep_aluRun (pc := 0xac6) (n := 2) (pcEnd := 0xaca)
    (ops := [(0xac6, .ADD .x10 .x0 .x2), (0xac8, .ADDI .x11 .x0 (.int64 24))]) (by decide) ?_
  refine verifyStep_jal (pc := 0xaca) (sz := 2) (tgt := 0x512) (rd := .x1) (off := -1464)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemZ24 : d6.dmem =⋆ WordsAt 0x0df0#32 (ws2.take 24) ⋆
      (WordsAt (0x0df0#32 + 96#32) (ws2.drop 24) ⋆
        (WordsAt 0x0d80#32 cal6 ⋆ MainTail u1' x31' u2' x32' startCyc flagW R)) := by
    have hm := hmem6M
    rw [mainMem_eq_tail] at hm
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 cal6) (WordsAt 0x0df0#32 ws2)
      (MainTail u1' x31' u2' x32' startCyc flagW R)
    rw [c] at hm
    have hsp24 := WordsAt_append 0x0df0#32 (ws2.take 24) (ws2.drop 24) (by simp [hws2L])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 24 ≤ ws2.length),
      show BitVec.ofNat 32 (4 * 24) = 96#32 by decide] at hsp24
    rw [hsp24, Std.ExtHashMap.sep_assoc] at hm
    exact hm
  refine eventually_verifyStep_join (zero_w_spec (n := 24) (retPc := 0xacc) (by decide)
    (by simp [hws2L]) (by decide) (by decide) (by decide) (by decide)
    (hFroSub _ 24 (by decide) (by decide)) (by vreg_norm) (by vreg_norm; exact hsp6)
    (by vreg_norm; decide) hmemZ24 hFro6 fun d7 hlp7 hmem7 hFro7 => ?_)
  have hsp7 : d7.regs.get .x2 = 0x0df0#32 := by rw [hlp7.1]; vreg_norm; exact hsp6
  let ws7 := List.replicate 24 0#32 ++ ws2.drop 24
  have hws7L : ws7.length = 96 := by simp [ws7, hws2L]
  have hmem7M : d7.dmem =⋆ MainMem cal6 ws7 u1' x31' u2' x32' startCyc flagW R := by
    have hre := WordsAt_append 0x0df0#32 (List.replicate 24 (0#32 : BitVec 32)) (ws2.drop 24)
      (by simp [hws2L])
    rw [List.length_replicate, show BitVec.ofNat 32 (4 * 24) = 96#32 by decide] at hre
    rw [← Std.ExtHashMap.sep_assoc, ← hre] at hmem7
    rw [mainMem_eq_tail]
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws7) (WordsAt 0x0d80#32 cal6)
      (MainTail u1' x31' u2' x32' startCyc flagW R)
    exact c ▸ hmem7
  refine verifyStep_alu (pc := 0xacc) (sz := 4) (op := .ADDI .x13 .x0 (.int64 256))
    (by decide) rfl ?_
  refine verifyStep_sw_wordsAt (pc := 0xad0) (sz := 4) (rs2 := .x13) (rs1 := .x2) (off := 524)
    (base := 0x0ffc#32) (ws := [flagW]) (i := 0) (by decide) (setFlag_mem hmem7M)
    (by simp) (by simp) (by vreg_norm; rw [hsp7]; decide) (by decide) ?_
  intro dm8 hdm8 hmem8
  have hx13_8 : (execAluOp 0xacc d7.regs (.ADDI .x13 .x0 (.int64 256))).get .x13 = 256#32 := by
    vreg_norm; decide
  rw [hx13_8] at hmem8
  have hFro8 : Fro dm8 := hdm8 ▸ framePreserved_idx_m (hFroSub 0x0ffc#32 1 (by decide) (by decide))
    (by decide) (by decide) hFro7
  have hws7_z2 : slotVal ws7 2 = 0 := by
    have h1 : slotWords ws7 2 = List.replicate 8 0#32 := by
      unfold slotWords ws7
      rw [List.drop_append_of_le_length (by decide), List.drop_replicate,
        List.take_append_of_le_length (by decide), List.take_replicate]
      rfl
    unfold slotVal; rw [h1, evalWords32_replicate_zero]
  have hOn7 : (jacPtOfSlots ws7).onCurve := by
    refine ⟨⟨(slotM ws7 0).isLt, (slotM ws7 1).isLt, (slotM ws7 2).isLt⟩, Or.inl ?_⟩
    have hm0 : slotM ws7 2 = 0 := slotM_eq_zero_iff.mpr (by rw [hws7_z2]; rfl)
    simp [jacPtOfSlots, hm0]
  have hInf7 : jacToAff (jacPtOfSlots ws7) = .inf := by
    unfold jacToAff
    have hm0 : slotM ws7 2 = 0 := slotM_eq_zero_iff.mpr (by rw [hws7_z2]; rfl)
    simp [jacPtOfSlots, hm0]
  have hws7_hi : ∀ j, 4 ≤ j → j < 12 → slotWords ws7 j = slotWords wsZ j := fun j hj1 hj2 => by
    have h1 : slotWords ws7 j = slotWords ws2 j := by
      unfold slotWords ws7
      rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append,
        List.drop_drop, List.length_replicate, show 24 + (8 * j - 24) = 8 * j by omega]
    exact h1.trans (hws2_hi j hj1 hj2)
  exact hcont _ cal6 ws7 u1' x31' u2' x32' hcal6L hws7L hu1'L hx31'L hu2'L hx32'L hu1'Eq hx31'Eq
    hu2'Eq hx32'Eq hOn7 (Or.inl hws7_z2) hInf7
    ((hws7_hi 9 (by decide) (by decide)).trans hZ9)
    ((hws7_hi 10 (by decide) (by decide)).trans hZ10)
    ((hws7_hi 11 (by decide) (by decide)).trans hZ11)
    (by vreg_norm; exact hsp7) (unSetFlag_mem (by simpa using hmem8)) hFro8.2 hFro8.1

private theorem main_scalars_zok_spec {dZ : MachineData 32}
    {calStk ws wsZ u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {s r z : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcalL : calStk.length = 28) (hwsZL : wsZ.length = 96)
    (hu1L : u1Ws.length = 8) (hx31L : x31Ws.length = 9)
    (hu2L : u2Ws.length = 8) (hx32L : x32Ws.length = 9)
    (hs1 : 1 ≤ s) (hsn : s < n256)
    (hS : slotVal ws 6 = s) (hR : slotVal ws 11 = r)
    (hZ6 : slotWords wsZ 6 = slotWords ws 6)
    (hZ8 : slotVal wsZ 8 = z % n256)
    (hZ9 : slotWords wsZ 9 = slotWords ws 9)
    (hZ10 : slotWords wsZ 10 = slotWords ws 10)
    (hZ11 : slotWords wsZ 11 = slotWords ws 11)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hspZ : dZ.regs.get .x2 = 0x0df0#32)
    (hmemZ : dZ.dmem =⋆ MainMem calStk wsZ u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    (hFroZ : F dZ.dmem ∧ HasVerifyRodata dZ.dmem)
    (hcont : ∀ (d' : MachineData 32) (cal' ws' u1' x31' u2' x32' : List (BitVec 32)),
      cal'.length = 28 → ws'.length = 96 →
      u1'.length = 8 → x31'.length = 9 → u2'.length = 8 → x32'.length = 9 →
      evalWords32 u1' = ordMul (z % n256) (ordInvChain s) →
      evalWords32 x31' = evalWords32 u1' + evalWords32 u1' / 2 →
      evalWords32 u2' = ordMul r (ordInvChain s) →
      evalWords32 x32' = evalWords32 u2' + evalWords32 u2' / 2 →
      (jacPtOfSlots ws').onCurve → Slot2Clean ws' →
      jacToAff (jacPtOfSlots ws') = .inf →
      slotWords ws' 9 = slotWords ws 9 →
      slotWords ws' 10 = slotWords ws 10 →
      slotWords ws' 11 = slotWords ws 11 →
      d'.regs.get .x2 = 0x0df0#32 →
      (d'.dmem =⋆ MainMem cal' ws' u1' x31' u2' x32' startCyc 256#32 R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0xad4⟩) :
    Eventually verifyStep post ⟨dZ, Int64.ofNat 0xa96⟩ := by
    let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
    have hFroAll : FramePreserved 0x0d80#32 160 Fro :=
      framePreserved_and hF (framePreserved_rodata (by decide) (by decide))
    have hFroSub : ∀ (base : BitVec 32) (n : Nat),
        0x0d80 ≤ base.toNat → base.toNat + 4 * n ≤ 0x1000 → FramePreserved base n Fro :=
      fun _ _ h1 h2 => framePreserved_main_sub hFroAll h1 h2
    -- 1. `beeu_inv_n(sp, sp+192)` (`0xa96..0xa9a`): `ws[0..31]` (slots 0..3), stack `[0x0dd0,
    -- 0x0df0)`
    refine verifyStep_aluRun (pc := 0xa96) (n := 2) (pcEnd := 0xa9a)
      (ops := [(0xa96, .ADD .x10 .x0 .x2), (0xa98, .ADDI .x11 .x2 (.int64 192))]) (by decide) ?_
    refine verifyStep_jal (pc := 0xa9a) (sz := 2) (tgt := 0x6b0) (rd := .x1) (off := -1002)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hwsZ_sp : WordsAt 0x0df0#32 wsZ =
        WordsAt 0x0df0#32 (wsZ.take 32) ⋆ WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) := by
      have h := WordsAt_append 0x0df0#32 (wsZ.take 32) (wsZ.drop 32) (by simp [hwsZL])
      rw [List.take_append_drop, List.length_take_of_le (by omega : 32 ≤ wsZ.length)] at h
      simpa [show BitVec.ofNat 32 (4 * 32) = 128#32 by decide] using h
    have hmemBeeu : dZ.dmem =⋆ WordsAt (0x0df0#32 - 32#32) (calStk.drop 20) ⋆
        (WordsAt 0x0df0#32 (wsZ.take 32) ⋆
          (WordsAt 0x0d80#32 (calStk.take 20) ⋆
            (WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) ⋆
              MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))) := by
      have hm := hmemZ
      rw [mainMem_eq_tail, calStk_split hcalL 8 (by decide), hwsZ_sp] at hm
      simp only [show BitVec.ofNat 32 (4 * 8) = 32#32 by decide,
        show 28 - 8 = 20 by decide, Std.ExtHashMap.sep_assoc] at hm
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 20))
        (WordsAt (0x0df0#32 - 32#32) (calStk.drop 20))
        (WordsAt 0x0df0#32 (wsZ.take 32) ⋆
          (WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) ⋆
            MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 20))
        (WordsAt 0x0df0#32 (wsZ.take 32))
        (WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) ⋆
          MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      rw [c1, c2] at hm
      exact hm
    have hsValZ : evalWords32 (slotWords wsZ 6) = s := by
      rw [hZ6]; exact hS
    refine eventually_verifyStep_join (beeu_inv_n_spec (retPc := 0xa9c) (sp := 0x0df0#32)
      (ws := 0x0df0#32) (sPtr := 0x0df0#32 + BitVec.ofNat 32 (32 * 6))
      (sWs := slotWords wsZ 6) (by simp [hwsZL]) (slotWords_len hwsZL (by decide))
      (by simp [hcalL]) (by decide) (by decide) (by rw [hsValZ]; exact hs1)
      (by rw [hsValZ]; exact hsn) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (Or.inl (by decide)) (Or.inr (Or.inl (by decide)))
      (framePreserved_main_sub hF (by decide) (by decide))
      (framePreserved_main_sub hF (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; exact hspZ) (by vreg_norm; exact hspZ)
      (by vreg_norm; rw [hspZ]; decide) hmemBeeu (mainMem_hasSlot hwsZL hmemZ 6 (by decide))
      hFroZ.2 hFroZ.1 fun d1 stk1 wsLo1 hstk1L hwsLo1L hsInvEq hsp1 hmem1 hro1 hF1 => ?_)
    let cal1 := calStk.take 20 ++ stk1
    let ws1 := wsLo1 ++ wsZ.drop 32
    have hcal1L : cal1.length = 28 := by simp [cal1, hcalL, hstk1L]
    have hws1L : ws1.length = 96 := by simp [ws1, hwsLo1L, hwsZL]
    have hmem1M : d1.dmem =⋆ MainMem cal1 ws1 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
      rw [mainMem_eq_tail, calStk_split hcal1L 8 (by decide)]
      have htk : cal1.take 20 = calStk.take 20 := by
        dsimp only [cal1]; rw [List.take_append_of_le_length (by simp [hcalL]),
          List.take_of_length_le (by simp [hcalL])]
      have hdr : cal1.drop 20 = stk1 := by
        dsimp only [cal1]; rw [List.drop_append, List.drop_of_length_le (by simp [hcalL]),
          List.nil_append, List.length_take_of_le (by omega : 20 ≤ calStk.length),
          Nat.sub_self, List.drop_zero]
      have hws1Re : WordsAt 0x0df0#32 ws1 =
          WordsAt 0x0df0#32 wsLo1 ⋆ WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) := by
        have h := WordsAt_append 0x0df0#32 wsLo1 (wsZ.drop 32) (by simp [hwsLo1L, hwsZL])
        rw [hwsLo1L, show BitVec.ofNat 32 (4 * 32) = 128#32 by decide] at h
        exact h
      rw [show 28 - 8 = 20 by decide, show BitVec.ofNat 32 (4 * 8) = 32#32 by decide,
        htk, hdr, hws1Re]
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 wsLo1)
        (WordsAt 0x0d80#32 (calStk.take 20))
        (WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) ⋆
          MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 32#32) stk1)
        (WordsAt 0x0d80#32 (calStk.take 20))
        (WordsAt 0x0df0#32 wsLo1 ⋆
          (WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) ⋆
            MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))
      rw [c1, c2] at hmem1
      simpa only [Std.ExtHashMap.sep_assoc] using hmem1
    have hws1_s2 : slotVal ws1 2 = ordInvChain s := by
      have hslot2 : slotWords ws1 2 = (wsLo1.drop 16).take 8 := by
        unfold slotWords ws1
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hwsLo1L])]
      unfold slotVal
      rw [hslot2, hsInvEq, hsValZ]
    have hws1_hi : ∀ j, 4 ≤ j → j < 12 → slotWords ws1 j = slotWords wsZ j := fun j hj1 hj2 => by
      unfold slotWords ws1
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        hwsLo1L]
      congr 2; omega
    -- 2. `fe_mul_mod_n(sp+64, sp+64, const_R2_n)` (`0xa9c..0xaa8`): `s_inv_mont` in slot 2
    refine verifyStep_aluRun (pc := 0xa9c) (n := 2) (pcEnd := 0xaa0)
      (ops := [(0xa9c, .ADDI .x10 .x2 (.int64 64)), (0xa9e, .ADD .x11 .x0 .x10)]) (by decide) ?_
    refine verifyStep_la (pc := 0xaa0) (rd := .x12) (addr := 0x0cc4#32) (hi := 0) (lo := 548)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0xaa8) (sz := 2) (tgt := 0x760) (rd := .x1) (off := -840)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemMn1 : d1.dmem =⋆ WordsAt (0x0df0#32 - 64#32) (cal1.drop 12) ⋆
        (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (slotWords ws1 2) ⋆
          ((WordsAt 0x0df0#32 (ws1.take 16) ⋆
            WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 3)) (ws1.drop 24)) ⋆
            (WordsAt 0x0d80#32 (cal1.take 12) ⋆
              MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))) := by
      have hm := hmem1M
      rw [mainMem_eq_tail, calStk_split hcal1L 16 (by decide),
        wordsAt_ws_slice hws1L (by decide : 2 < 12)] at hm
      simp only [show BitVec.ofNat 32 (4 * 16) = 64#32 by decide,
        show 28 - 16 = 12 by decide, Std.ExtHashMap.sep_assoc] at hm
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal1.take 12))
        (WordsAt (0x0df0#32 - 64#32) (cal1.drop 12))
        (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (slotWords ws1 2) ⋆
          (WordsAt 0x0df0#32 (ws1.take 16) ⋆
            (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 3)) (ws1.drop 24) ⋆
              MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)))
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal1.take 12))
        (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (slotWords ws1 2))
        (WordsAt 0x0df0#32 (ws1.take 16) ⋆
          (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 3)) (ws1.drop 24) ⋆
            MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))
      have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal1.take 12))
        (WordsAt 0x0df0#32 (ws1.take 16))
        (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 3)) (ws1.drop 24) ⋆
          MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal1.take 12))
        (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 3)) (ws1.drop 24))
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      rw [c1, c2, c3, c4] at hm
      simpa only [Std.ExtHashMap.sep_assoc] using hm
    refine eventually_verifyStep_join (fe_mul_mod_n_spec (retPc := 0xaaa) (sp := 0x0df0#32)
      (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 2))
      (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (b := 0x0cc4#32)
      (aWs := slotWords ws1 2) (bWs := constR2nWords)
      (slotWords_len hws1L (by decide)) (slotWords_len hws1L (by decide)) (by decide)
      (by simp [hcal1L]) (by rw [evalWords32_constR2n]; exact Nat.mod_lt _ n256_pos)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
      (Or.inr (by decide)) (Or.inl (by decide))
      (framePreserved_main_sub hF (by decide) (by decide))
      (framePreserved_main_sub hF (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; exact hsp1) (by vreg_norm; rw [hsp1]; decide)
      (by vreg_norm; rw [hsp1]; decide) (by vreg_norm)
      hmemMn1 (mainMem_hasSlot hws1L hmem1M 2 (by decide)) (hasVerifyRodata_constR2n hro1)
      hro1 hF1 fun d2 stk2 sInvM hstk2L hsInvML hsInvMLt hsInvMCong hsp2 _ hmem2 hro2 hF2 => ?_)
    let cal2 := cal1.take 12 ++ stk2
    let ws2 := setSlotWords ws1 2 sInvM
    have hcal2L : cal2.length = 28 := by simp [cal2, hcal1L, hstk2L]
    have hws2L : ws2.length = 96 := setSlotWords_len hws1L hsInvML (by decide)
    have hmem2M : d2.dmem =⋆ MainMem cal2 ws2 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
      rw [mainMem_eq_tail, calStk_split hcal2L 16 (by decide)]
      have htk : cal2.take 12 = cal1.take 12 := by
        dsimp only [cal2]; rw [List.take_append_of_le_length (by simp [hcal1L]),
          List.take_of_length_le (by simp [hcal1L])]
      have hdr : cal2.drop 12 = stk2 := by
        dsimp only [cal2]; rw [List.drop_append, List.drop_of_length_le (by simp [hcal1L]),
          List.nil_append, List.length_take_of_le (by omega : 12 ≤ cal1.length),
          Nat.sub_self, List.drop_zero]
      rw [show 28 - 16 = 12 by decide, show BitVec.ofNat 32 (4 * 16) = 64#32 by decide, htk, hdr]
      rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 2)) sInvM),
        wordsAt_ws_rejoin hws1L hsInvML (by decide)] at hmem2
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws2)
        (WordsAt 0x0d80#32 (cal1.take 12)) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 64#32) stk2)
        (WordsAt 0x0d80#32 (cal1.take 12))
        (WordsAt 0x0df0#32 ws2 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      rw [c1, c2, ← Std.ExtHashMap.sep_assoc (WordsAt 0x0d80#32 (cal1.take 12))] at hmem2
      exact hmem2
    have hsInvMEq : evalWords32 sInvM = (ordInvChain s * 2 ^ 256) % n256 := by
      rw [evalWords32_constR2n] at hsInvMCong
      have h1 : (evalWords32 sInvM * 2 ^ 256) % n256 =
          ((ordInvChain s * 2 ^ 256) * 2 ^ 256) % n256 := by
        unfold slotVal at hws1_s2
        rw [hsInvMCong, hws1_s2, Nat.mul_mod_mod, Nat.mul_assoc]
      have h2 := mod_n256_cancel_pow256 h1
      rwa [Nat.mod_eq_of_lt hsInvMLt] at h2
    have hws2_s2 : slotWords ws2 2 = sInvM := by
      dsimp only [ws2]; rw [slotWords_setSlotWords hws1L hsInvML (by decide) (by decide),
        ite_eq_left rfl]
    have hws2_hi : ∀ j, 4 ≤ j → j < 12 → slotWords ws2 j = slotWords wsZ j := fun j hj1 hj2 => by
      dsimp only [ws2]
      rw [slotWords_setSlotWords hws1L hsInvML (by decide) hj2, ite_eq_right (by omega)]
      exact hws1_hi j hj1 hj2
    -- 3. `fe_mul_mod_n(sp+384, sp+256, sp+64)` (`0xaaa..0xab0`): `u1` at `0x0f70`
    refine verifyStep_aluRun (pc := 0xaaa) (n := 3) (pcEnd := 0xab0)
      (ops := [(0xaaa, .ADDI .x10 .x2 (.int64 384)), (0xaac, .ADDI .x11 .x2 (.int64 256)),
        (0xaae, .ADDI .x12 .x2 (.int64 64))]) (by decide) ?_
    refine verifyStep_jal (pc := 0xab0) (sz := 2) (tgt := 0x760) (rd := .x1) (off := -848)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemMn2 : d2.dmem =⋆ WordsAt (0x0df0#32 - 64#32) (cal2.drop 12) ⋆
        (WordsAt 0x0f70#32 u1Ws ⋆
          (WordsAt 0x0d80#32 (cal2.take 12) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
            (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
              (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
      have hm := hmem2M
      unfold MainMem at hm
      rw [calStk_split hcal2L 16 (by decide)] at hm
      simp only [show BitVec.ofNat 32 (4 * 16) = 64#32 by decide,
        show 28 - 16 = 12 by decide, Std.ExtHashMap.sep_assoc] at hm
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal2.take 12))
        (WordsAt (0x0df0#32 - 64#32) (cal2.drop 12))
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
          (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws2) (WordsAt 0x0f70#32 u1Ws)
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
      have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal2.take 12))
        (WordsAt 0x0f70#32 u1Ws)
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
          (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
            (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
      rw [c1, c2, c3] at hm
      exact hm
    refine eventually_verifyStep_join (fe_mul_mod_n_spec (retPc := 0xab2) (sp := 0x0df0#32)
      (dst := 0x0f70#32) (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 8))
      (b := 0x0df0#32 + BitVec.ofNat 32 (32 * 2))
      (aWs := slotWords ws2 8) (bWs := sInvM) hu1L (slotWords_len hws2L (by decide)) hsInvML
      (by simp [hcal2L]) hsInvMLt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (framePreserved_main_sub hF (by decide) (by decide))
      (framePreserved_main_sub hF (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; exact hsp2) (by vreg_norm; rw [hsp2]; decide)
      (by vreg_norm; rw [hsp2]; decide) (by vreg_norm; rw [hsp2]; decide)
      hmemMn2 (mainMem_hasSlot hws2L hmem2M 8 (by decide))
      (by rw [← hws2_s2]; exact mainMem_hasSlot hws2L hmem2M 2 (by decide))
      hro2 hF2 fun d3 stk3 u1' hstk3L hu1'L hu1'Lt hu1'Cong hsp3 _ hmem3 hro3 hF3 => ?_)
    let cal3 := cal2.take 12 ++ stk3
    have hcal3L : cal3.length = 28 := by simp [cal3, hcal2L, hstk3L]
    have hmem3M : d3.dmem =⋆ MainMem cal3 ws2 u1' x31Ws u2Ws x32Ws startCyc flagW R := by
      unfold MainMem
      rw [calStk_split hcal3L 16 (by decide)]
      have htk : cal3.take 12 = cal2.take 12 := by
        dsimp only [cal3]; rw [List.take_append_of_le_length (by simp [hcal2L]),
          List.take_of_length_le (by simp [hcal2L])]
      have hdr : cal3.drop 12 = stk3 := by
        dsimp only [cal3]; rw [List.drop_append, List.drop_of_length_le (by simp [hcal2L]),
          List.nil_append, List.length_take_of_le (by omega : 12 ≤ cal2.length),
          Nat.sub_self, List.drop_zero]
      rw [show 28 - 16 = 12 by decide, show BitVec.ofNat 32 (4 * 16) = 64#32 by decide, htk, hdr]
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1')
        (WordsAt 0x0d80#32 (cal2.take 12))
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
          (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
            (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1') (WordsAt 0x0df0#32 ws2)
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
      have c3 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 64#32) stk3)
        (WordsAt 0x0d80#32 (cal2.take 12))
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
          (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
      rw [c1, c2, c3] at hmem3
      simpa only [Std.ExtHashMap.sep_assoc] using hmem3
    have hu1'Eq : evalWords32 u1' = ordMul (z % n256) (ordInvChain s) := by
      have hz8 : evalWords32 (slotWords ws2 8) = z % n256 := by
        rw [hws2_hi 8 (by decide) (by decide)]; exact hZ8
      rw [hz8, hsInvMEq, Nat.mul_mod_mod, ← Nat.mul_assoc] at hu1'Cong
      have h1 := mod_n256_cancel_pow256 hu1'Cong
      rw [Nat.mod_eq_of_lt hu1'Lt] at h1
      exact h1
    -- 4. `fe_mul_mod_n(sp+452, sp+352, sp+64)` (`0xab2..0xab8`): `u2` at `0x0fb4`
    refine verifyStep_aluRun (pc := 0xab2) (n := 3) (pcEnd := 0xab8)
      (ops := [(0xab2, .ADDI .x10 .x2 (.int64 452)), (0xab4, .ADDI .x11 .x2 (.int64 352)),
        (0xab6, .ADDI .x12 .x2 (.int64 64))]) (by decide) ?_
    refine verifyStep_jal (pc := 0xab8) (sz := 2) (tgt := 0x760) (rd := .x1) (off := -856)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemMn3 : d3.dmem =⋆ WordsAt (0x0df0#32 - 64#32) (cal3.drop 12) ⋆
        (WordsAt 0x0fb4#32 u2Ws ⋆
          (WordsAt 0x0d80#32 (cal3.take 12) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
            (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
              (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
      have hm := hmem3M
      unfold MainMem at hm
      rw [calStk_split hcal3L 16 (by decide)] at hm
      simp only [show BitVec.ofNat 32 (4 * 16) = 64#32 by decide,
        show 28 - 16 = 12 by decide, Std.ExtHashMap.sep_assoc] at hm
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal3.take 12))
        (WordsAt (0x0df0#32 - 64#32) (cal3.drop 12))
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
          (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0fb4#32 u2Ws)
        (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
      have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1') (WordsAt 0x0fb4#32 u2Ws)
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
      have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws2) (WordsAt 0x0fb4#32 u2Ws)
        (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
      have c5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal3.take 12))
        (WordsAt 0x0fb4#32 u2Ws)
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
          (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
            (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
      rw [c1, c2, c3, c4, c5] at hm
      exact hm
    refine eventually_verifyStep_join (fe_mul_mod_n_spec (retPc := 0xaba) (sp := 0x0df0#32)
      (dst := 0x0fb4#32) (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 11))
      (b := 0x0df0#32 + BitVec.ofNat 32 (32 * 2))
      (aWs := slotWords ws2 11) (bWs := sInvM) hu2L (slotWords_len hws2L (by decide)) hsInvML
      (by simp [hcal3L]) hsInvMLt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (framePreserved_main_sub hF (by decide) (by decide))
      (framePreserved_main_sub hF (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; exact hsp3) (by vreg_norm; rw [hsp3]; decide)
      (by vreg_norm; rw [hsp3]; decide) (by vreg_norm; rw [hsp3]; decide)
      hmemMn3 (mainMem_hasSlot hws2L hmem3M 11 (by decide))
      (by rw [← hws2_s2]; exact mainMem_hasSlot hws2L hmem3M 2 (by decide))
      hro3 hF3 fun d4 stk4 u2' hstk4L hu2'L hu2'Lt hu2'Cong hsp4 _ hmem4 hro4 hF4 => ?_)
    let cal4 := cal3.take 12 ++ stk4
    have hcal4L : cal4.length = 28 := by simp [cal4, hcal3L, hstk4L]
    have hmem4M : d4.dmem =⋆ MainMem cal4 ws2 u1' x31Ws u2' x32Ws startCyc flagW R := by
      unfold MainMem
      rw [calStk_split hcal4L 16 (by decide)]
      have htk : cal4.take 12 = cal3.take 12 := by
        dsimp only [cal4]; rw [List.take_append_of_le_length (by simp [hcal3L]),
          List.take_of_length_le (by simp [hcal3L])]
      have hdr : cal4.drop 12 = stk4 := by
        dsimp only [cal4]; rw [List.drop_append, List.drop_of_length_le (by simp [hcal3L]),
          List.nil_append, List.length_take_of_le (by omega : 12 ≤ cal3.length),
          Nat.sub_self, List.drop_zero]
      rw [show 28 - 16 = 12 by decide, show BitVec.ofNat 32 (4 * 16) = 64#32 by decide, htk, hdr]
      have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2')
        (WordsAt 0x0d80#32 (cal3.take 12))
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
          (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
            (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
      have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2') (WordsAt 0x0df0#32 ws2)
        (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
      have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2') (WordsAt 0x0f70#32 u1')
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
      have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2') (WordsAt 0x0f90#32 x31Ws)
        (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
      have c5 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 64#32) stk4)
        (WordsAt 0x0d80#32 (cal3.take 12))
        (WordsAt 0x0df0#32 ws2 ⋆ (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
          (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))
      rw [c1, c2, c3, c4, c5] at hmem4
      simpa only [Std.ExtHashMap.sep_assoc] using hmem4
    have hu2'Eq : evalWords32 u2' = ordMul r (ordInvChain s) := by
      have hr11 : evalWords32 (slotWords ws2 11) = r := by
        rw [hws2_hi 11 (by decide) (by decide), hZ11]; exact hR
      rw [hr11, hsInvMEq, Nat.mul_mod_mod, ← Nat.mul_assoc] at hu2'Cong
      have h1 := mod_n256_cancel_pow256 hu2'Cong
      rw [Nat.mod_eq_of_lt hu2'Lt] at h1
      exact h1
    exact main_scalars_tail_spec hcal4L hws2L hu1'L hx31L hu2'L hx32L hu1'Eq hu2'Eq hws2_hi
      hZ9 hZ10 hZ11 hF hsp4 hmem4M hro4 hF4 hcont

/-- Phase 2 of `main` (`0xa7a..0xad4`): prepares `u1, u2, x3_1, x3_2`, initializes `R = ∞` in
slots `0..2` and loop index `256` at `0x0ffc`, preserving slots `9, 10, 11` (`Qx, Qy, r`). -/
theorem main_scalars_spec {d : MachineData 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {s r z qx qy : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcalL : calStk.length = 28) (hwsL : ws.length = 96)
    (hu1L : u1Ws.length = 8) (hx31L : x31Ws.length = 9)
    (hu2L : u2Ws.length = 8) (hx32L : x32Ws.length = 9)
    (_hr1 : 1 ≤ r) (_hrn : r < n256) (hs1 : 1 ≤ s) (hsn : s < n256)
    (hS : slotVal ws 6 = s) (hZ : slotVal ws 8 = z) (hR : slotVal ws 11 = r)
    (_hQx : slotM ws 9 = toFp qx) (_hQy : slotM ws 10 = toFp qy)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hsp : d.regs.get .x2 = 0x0df0#32)
    (hmem : d.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hcont : ∀ (d' : MachineData 32) (cal' ws' u1' x31' u2' x32' : List (BitVec 32)),
      cal'.length = 28 → ws'.length = 96 →
      u1'.length = 8 → x31'.length = 9 → u2'.length = 8 → x32'.length = 9 →
      evalWords32 u1' = ordMul (z % n256) (ordInvChain s) →
      evalWords32 x31' = evalWords32 u1' + evalWords32 u1' / 2 →
      evalWords32 u2' = ordMul r (ordInvChain s) →
      evalWords32 x32' = evalWords32 u2' + evalWords32 u2' / 2 →
      (jacPtOfSlots ws').onCurve → Slot2Clean ws' →
      jacToAff (jacPtOfSlots ws') = .inf →
      slotWords ws' 9 = slotWords ws 9 →
      slotWords ws' 10 = slotWords ws 10 →
      slotWords ws' 11 = slotWords ws 11 →
      d'.regs.get .x2 = 0x0df0#32 →
      (d'.dmem =⋆ MainMem cal' ws' u1' x31' u2' x32' startCyc 256#32 R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0xad4⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0xa7a⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroAll : FramePreserved 0x0d80#32 160 Fro :=
    framePreserved_and hF (framePreserved_rodata (by decide) (by decide))
  have hFroSub : ∀ (base : BitVec 32) (n : Nat),
      0x0d80 ≤ base.toNat → base.toNat + 4 * n ≤ 0x1000 → FramePreserved base n Fro :=
    fun _ _ h1 h2 => framePreserved_main_sub hFroAll h1 h2
  have hZok := fun dZ wsZ hwsZL hZ6 hZ8 hZ9 hZ10 hZ11 hspZ hmemZ hFroZ =>
    main_scalars_zok_spec (dZ := dZ) (wsZ := wsZ) (flagW := flagW) hcalL hwsZL hu1L hx31L hu2L
      hx32L hs1 hsn hS hR hZ6 hZ8 hZ9 hZ10 hZ11 hF hspZ hmemZ hFroZ hcont
  -- Reduce `z` (slot 8) mod `n256` (`0xa7a..0xa94`)
  refine verifyStep_alu (pc := 0xa7a) (sz := 2) (op :=
    .ADDI .x10 .x2 (.int64 256)) (by decide) rfl ?_
  refine verifyStep_la (pc := 0xa7c) (rd := .x11) (addr := 0x0c44#32) (hi := 0) (lo := 456)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_jal (pc := 0xa84) (sz := 2) (tgt := 0x564) (rd := .x1) (off := -1312)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (lt8_spec (retPc := 0xa86)
    (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 8)) (b := 0x0c44#32)
    (xs := slotWords ws 8) (ys := constNWords) (slotWords_len hwsL (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by vreg_norm) (by vreg_norm; rw [hsp]; decide) (by vreg_norm)
    (mainMem_hasSlot hwsL hmem 8 (by decide)) (hasVerifyRodata_constN hro)
    fun d1 hd1m hlp1 ha0_1 => ?_)
  have hsp1 : d1.regs.get .x2 = 0x0df0#32 := by rw [hlp1.1]; vreg_norm; exact hsp
  refine verifyStep_bne (pc := 0xa86) (sz := 2) (tgt := 0xa96) (rs1 := .x10) (rs2 := .x0)
    (off := 16) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_1, RegFile.get_x0, evalWords32_constN]
  by_cases hzLt : slotVal ws 8 < n256
  · rw [ite_eq_left (by exact hzLt : evalWords32 (slotWords ws 8) < n256),
      ite_eq_left (by decide : 1#32 ≠ 0#32)]
    exact hZok d1 ws hwsL rfl (by rw [hZ, Nat.mod_eq_of_lt (by omega)]) rfl rfl rfl hsp1
      (hd1m.symm ▸ hmem) (hd1m.symm ▸ ⟨hFd, hro⟩)
  · rw [ite_eq_right (by exact hzLt : ¬evalWords32 (slotWords ws 8) < n256),
      ite_eq_right (fun h => h rfl)]
    refine verifyStep_aluRun (pc := 0xa88) (n := 2) (pcEnd := 0xa8c)
      (ops := [(0xa88, .ADDI .x10 .x2 (.int64 256)), (0xa8a, .ADD .x11 .x0 .x10)]) (by decide) ?_
    refine verifyStep_la (pc := 0xa8c) (rd := .x12) (addr := 0x0c44#32) (hi := 0) (lo := 440)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0xa94) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -1256)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemS8 : d1.dmem =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 8)) (slotWords ws 8) ⋆
        ((WordsAt 0x0df0#32 (ws.take 64) ⋆
          WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 9)) (ws.drop 72)) ⋆
          (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
      have hm : d1.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R :=
        hd1m.symm ▸ hmem
      rw [mainMem_eq_tail] at hm
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0df0#32 ws)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      rw [c, wordsAt_ws_slice hwsL (by decide : 8 < 12), Std.ExtHashMap.sep_assoc] at hm
      exact hm
    refine eventually_verifyStep_join (sub8_spec (retPc := 0xa96)
      (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 8)) (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 8))
      (b := 0x0c44#32) (xs := slotWords ws 8) (ys := constNWords)
      (slotWords_len hwsL (by decide)) (slotWords_len hwsL (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl rfl) (Or.inr (Or.inr (by decide))) (hFroSub _ 8 (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; rw [hsp1]; decide) (by vreg_norm; rw [hsp1]; decide)
      (by vreg_norm) hmemS8 (hd1m.symm ▸ ⟨hFd, hro⟩)
      (hd1m.symm ▸ mainMem_hasSlot hwsL hmem 8 (by decide))
      (hasVerifyRodata_constN (hd1m.symm ▸ hro))
      fun d2 zOut bout hzOutL hbout hsubEq hlp2 _ hmem2 hFro2 => ?_)
    let wsZ := setSlotWords ws 8 zOut
    have hwsZL : wsZ.length = 96 := setSlotWords_len hwsL hzOutL (by decide)
    have hmem2M : d2.dmem =⋆ MainMem calStk wsZ u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
      rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 8)) zOut),
        wordsAt_ws_rejoin hwsL hzOutL (by decide)] at hmem2
      rw [mainMem_eq_tail]
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 wsZ) (WordsAt 0x0d80#32 calStk)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      exact c ▸ hmem2
    have hzMod : slotVal wsZ 8 = z % n256 := by
      have h1 : slotVal wsZ 8 = evalWords32 zOut := by
        unfold slotVal wsZ
        rw [slotWords_setSlotWords hwsL hzOutL (by decide) (by decide), ite_eq_left rfl]
      rw [h1]
      rw [evalWords32_constN] at hsubEq
      have hzEq : evalWords32 (slotWords ws 8) = z := hZ
      have hzLtN : ¬z < n256 := by rw [← hZ]; exact hzLt
      have hzLt2 := evalWords32_8_lt (slotWords_len hwsL (by decide : 8 < 12))
      have hzoLt := evalWords32_8_lt hzOutL
      have h2n := pow256_lt_2n256
      have hb0 : bout.toNat = 0 := by omega
      rw [hb0, Nat.zero_mul, Nat.add_zero] at hsubEq
      have hzge : n256 ≤ z := by omega
      have hzn : z - n256 < n256 := by omega
      rw [Nat.mod_eq_sub_mod hzge, Nat.mod_eq_of_lt hzn]
      omega
    exact hZok d2 wsZ hwsZL
      (by dsimp only [wsZ]; rw [slotWords_setSlotWords hwsL hzOutL (by decide) (by decide),
        ite_eq_right (by decide)])
      hzMod
      (by dsimp only [wsZ]; rw [slotWords_setSlotWords hwsL hzOutL (by decide) (by decide),
        ite_eq_right (by decide)])
      (by dsimp only [wsZ]; rw [slotWords_setSlotWords hwsL hzOutL (by decide) (by decide),
        ite_eq_right (by decide)])
      (by dsimp only [wsZ]; rw [slotWords_setSlotWords hwsL hzOutL (by decide) (by decide),
        ite_eq_right (by decide)])
      (by rw [hlp2.1]; vreg_norm; exact hsp1) hmem2M hFro2

/-! ## 3. Phase 3 (`0xad4..0xb26`): 257-Step Shamir's Trick Loop -/

/-- Phase 3 of `main` (`0xad4..0xb26`): runs `k` iterations (`i = k-1 .. 0`) of Shamir's trick,
matching `shamirAffLoop u1 u2 G_aff (.pt qx qy) k` identically. -/
private theorem nafBit_mem (u i : Nat) :
    joyeYenNafBit u i = -1 ∨ joyeYenNafBit u i = 0 ∨ joyeYenNafBit u i = 1 := by
  unfold joyeYenNafBit
  have h1 : (u + u / 2) / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : u / 2 ^ (i + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  split <;> omega

private theorem bv32_ofNat_slt_zero_false {m : Nat} (hm : m < 256) :
    (BitVec.ofNat 32 m).slt 0#32 = false := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond]
  have hlt31 : m < 2 ^ 31 :=
    Nat.lt_of_lt_of_le (show m < 2 ^ 8 by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 8 ≤ 31))
  have hlt32 : m < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (show m < 2 ^ 8 by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 8 ≤ 32))
  have htn : (BitVec.ofNat 32 m).toNat = m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt32
  have h2m : 2 * m < 2 ^ 32 := by
    have hpow : 2 ^ 32 = 2 * 2 ^ 31 := by
      rw [show (32 : Nat) = 1 + 31 by decide, Nat.pow_add, Nat.pow_one]
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left hlt31 (by decide : 0 < 2)
  rw [htn, ite_eq_left h2m, show (0#32 : BitVec 32).toInt = 0 from rfl]
  exact decide_eq_false (by omega)

private theorem bv32_zero_sub1_slt_zero :
    (BitVec.ofNat 32 0 + (-1 : Int64).toBitVec.setWidth 32).slt 0#32 = true := by decide

theorem main_shamir_loop_spec {u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc : BitVec 32} {qx qy : Nat} {R F : Mem 32 → Prop}
    {post : MachineState 32 → Prop}
    (hu1L : u1Ws.length = 8) (hx31L : x31Ws.length = 9)
    (hu2L : u2Ws.length = 8) (hx32L : x32Ws.length = 9)
    (hx31Eq : evalWords32 x31Ws = evalWords32 u1Ws + evalWords32 u1Ws / 2)
    (hx32Eq : evalWords32 x32Ws = evalWords32 u2Ws + evalWords32 u2Ws / 2)
    (hQon : (AffPt.pt qx qy).onCurve)
    (hF : FramePreserved 0x0d80#32 160 F) :
    ∀ (k : Nat) (d : MachineData 32) (calStk ws : List (BitVec 32)),
      1 ≤ k → k ≤ 257 → calStk.length = 28 → ws.length = 96 →
      (jacPtOfSlots ws).onCurve → Slot2Clean ws →
      slotM ws 9 = toFp qx → slotM ws 10 = toFp qy →
      d.regs.get .x2 = 0x0df0#32 →
      (d.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 (k - 1)) R) →
      HasVerifyRodata d.dmem → F d.dmem →
      (∀ (d' : MachineData 32) (cal' ws' : List (BitVec 32)) (flag' : BitVec 32),
        cal'.length = 28 → ws'.length = 96 →
        (jacPtOfSlots ws').onCurve → Slot2Clean ws' →
        jacToAff (jacPtOfSlots ws') =
          shamirAffLoop (evalWords32 u1Ws) (evalWords32 u2Ws) G_aff (.pt qx qy) k
            (jacToAff (jacPtOfSlots ws)) →
        slotWords ws' 11 = slotWords ws 11 →
        d'.regs.get .x2 = 0x0df0#32 →
        (d'.dmem =⋆ MainMem cal' ws' u1Ws x31Ws u2Ws x32Ws startCyc flag' R) →
        HasVerifyRodata d'.dmem → F d'.dmem →
        Eventually verifyStep post ⟨d', Int64.ofNat 0xb26⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0xad4⟩ := by
  have hGon : G_aff.onCurve := by unfold G_aff AffPt.onCurve; decide
  have hGxM : toFp (evalWords32 tbl1cGxWords) * toFp p256RInv = toFp Gx := by
    rw [evalWords32_tbl1cGx, toFp_toMont_cancel]
  have hGyM : toFp (evalWords32 tbl1cGyWords) * toFp p256RInv = toFp Gy := by
    rw [evalWords32_tbl1cGy, toFp_toMont_cancel]
  have hFroAll : FramePreserved 0x0d80#32 160 (fun dm => F dm ∧ HasVerifyRodata dm) :=
    framePreserved_and hF (framePreserved_rodata (by decide) (by decide))
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ j ih =>
    intro d calStk ws _ hjLe hcalL hwsL hOn hCl hQx hQy hsp hmem hro hFd hcont
    -- Step A: if `Z ≠ 0` double `R` (`0xad4..0xae6`)
    have hAfterDbl : ∀ (d1 : MachineData 32) (cal1 ws1 : List (BitVec 32)),
        cal1.length = 28 → ws1.length = 96 →
        (jacPtOfSlots ws1).onCurve → Slot2Clean ws1 →
        jacToAff (jacPtOfSlots ws1) =
          affAdd (jacToAff (jacPtOfSlots ws)) (jacToAff (jacPtOfSlots ws)) →
        slotWords ws1 9 = slotWords ws 9 → slotWords ws1 10 = slotWords ws 10 →
        slotWords ws1 11 = slotWords ws 11 →
        d1.regs.get .x2 = 0x0df0#32 →
        (d1.dmem =⋆ MainMem cal1 ws1 u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R) →
        HasVerifyRodata d1.dmem → F d1.dmem →
        Eventually verifyStep post ⟨d1, Int64.ofNat 0xae6⟩ := by
      intro d1 cal1 ws1 hcal1L hws1L hOn1 hCl1 hAff1 h9_1 h10_1 h11_1 hsp1 hmem1 hro1 hF1
      -- Step B: `get_naf_bit(x3_1, u1, j)` + optional `point_add_aff_ws(±G)` (`0xae6..0xb02`)
      have hAfterU1 : ∀ (d2 : MachineData 32) (cal2 ws2 : List (BitVec 32)),
          cal2.length = 28 → ws2.length = 96 →
          (jacPtOfSlots ws2).onCurve → Slot2Clean ws2 →
          jacToAff (jacPtOfSlots ws2) =
            (if joyeYenNafBit (evalWords32 u1Ws) j = 0 then jacToAff (jacPtOfSlots ws1)
             else affAdd (jacToAff (jacPtOfSlots ws1))
               (if joyeYenNafBit (evalWords32 u1Ws) j < 0 then affNeg G_aff else G_aff)) →
          slotWords ws2 9 = slotWords ws 9 → slotWords ws2 10 = slotWords ws 10 →
          slotWords ws2 11 = slotWords ws 11 →
          d2.regs.get .x2 = 0x0df0#32 →
          (d2.dmem =⋆ MainMem cal2 ws2 u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R) →
          HasVerifyRodata d2.dmem → F d2.dmem →
          Eventually verifyStep post ⟨d2, Int64.ofNat 0xb02⟩ := by
        intro d2 cal2 ws2 hcal2L hws2L hOn2 hCl2 hAff2 h9_2 h10_2 h11_2 hsp2 hmem2 hro2 hF2
        -- Step C: `get_naf_bit(x3_2, u2, j)` + optional `point_add_aff_ws(±Q)` (`0xb02..0xb18`)
        have hAfterU2 : ∀ (d3 : MachineData 32) (cal3 ws3 : List (BitVec 32)),
            cal3.length = 28 → ws3.length = 96 →
            (jacPtOfSlots ws3).onCurve → Slot2Clean ws3 →
            jacToAff (jacPtOfSlots ws3) =
              shamirAffStep G_aff (.pt qx qy) (jacToAff (jacPtOfSlots ws))
                (joyeYenNafBit (evalWords32 u1Ws) j) (joyeYenNafBit (evalWords32 u2Ws) j) →
            slotWords ws3 9 = slotWords ws 9 → slotWords ws3 10 = slotWords ws 10 →
            slotWords ws3 11 = slotWords ws 11 →
            d3.regs.get .x2 = 0x0df0#32 →
            (d3.dmem =⋆ MainMem cal3 ws3 u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R) →
            HasVerifyRodata d3.dmem → F d3.dmem →
            Eventually verifyStep post ⟨d3, Int64.ofNat 0xb18⟩ := by
          intro d3 cal3 ws3 hcal3L hws3L hOn3 hCl3 hAff3 h9_3 h10_3 h11_3 hsp3 hmem3 hro3 hF3
          -- Step D: decrement `524(sp)` and branch `bgez` (`0xb18..0xb22`)
          refine verifyStep_lw (pc := 0xb18) (sz := 4) (rd := .x13) (rs1 := .x2) (off := 524)
            (v := BitVec.ofNat 32 j) (by decide)
            (by rw [hsp3, show (0x0df0#32 : BitVec 32) + (524 : Int64).toBitVec.setWidth 32 =
              0x0ffc#32 by decide]
                exact mainMem_hasFlag hmem3)
            (by rw [hsp3]; decide) ?_
          refine verifyStep_alu (pc := 0xb1c) (sz := 2) (op := .ADDI .x13 .x13 (.int64 (-1)))
            (by decide) rfl ?_
          let jNext := BitVec.ofNat 32 j + (-1 : Int64).toBitVec.setWidth 32
          refine verifyStep_sw_wordsAt (pc := 0xb1e) (sz := 4) (rs2 := .x13) (rs1 := .x2)
            (off := 524) (base := 0x0ffc#32) (ws := [BitVec.ofNat 32 j]) (i := 0) (by decide)
            (setFlag_mem hmem3) (by simp only [List.length_singleton]; decide) (by simp)
            (by vreg_norm; rw [hsp3]; decide) (by decide) ?_
          intro dm4 hdm4 hmem4
          have hx13_4 : (execAluOp 0xb1c (d3.regs.set .x13 (BitVec.ofNat 32 j))
              (.ADDI .x13 .x13 (.int64 (-1)))).get .x13 = jNext := by vreg_norm; rfl
          rw [hx13_4] at hmem4
          have hFro4 : F dm4 ∧ HasVerifyRodata dm4 := hdm4 ▸ framePreserved_idx_m
            (framePreserved_main_sub (base := 0x0ffc#32) (n := 1) hFroAll (by decide) (by decide))
            (by decide) (by decide) ⟨hF3, hro3⟩
          refine verifyStep_bge (pc := 0xb22) (sz := 4) (tgt := 0xad4) (rs1 := .x13) (rs2 := .x0)
            (off := -78) (by decide) (by decide) (by decide) (by decide) ?_
          vreg_norm
          cases j with
          | zero =>
            rw [bv32_zero_sub1_slt_zero, Bool.not_true, ite_eq_right (by decide)]
            have hAff0 : jacToAff (jacPtOfSlots ws3) =
                shamirAffLoop (evalWords32 u1Ws) (evalWords32 u2Ws) G_aff (.pt qx qy) 1
                  (jacToAff (jacPtOfSlots ws)) := by
              unfold shamirAffLoop; exact hAff3
            have hmem4' : dm4 =⋆ WordsAt 0x0ffc#32 [jNext] ⋆
                (WordsAt 0x0d80#32 cal3 ⋆ (WordsAt 0x0df0#32 ws3 ⋆ (WordsAt 0x0f70#32 u1Ws ⋆
                  (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
                    (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))))) := by
              rw [List.set_cons_zero] at hmem4; exact hmem4
            exact hcont _ cal3 ws3 jNext hcal3L hws3L hOn3 hCl3 hAff0 h11_3
              (by vreg_norm; exact hsp3) (unSetFlag_mem hmem4') hFro4.2 hFro4.1
          | succ m =>
            have hjn : BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 =
                BitVec.ofNat 32 m := bv32_sub_1_nat m
            have hslt : (BitVec.ofNat 32 m).slt 0#32 = false :=
              bv32_ofNat_slt_zero_false (by omega)
            rw [hjn, hslt, Bool.not_false, ite_eq_left rfl]
            have hQx3 : slotM ws3 9 = toFp qx := by unfold slotM slotVal; rw [h9_3]; exact hQx
            have hQy3 : slotM ws3 10 = toFp qy := by unfold slotM slotVal; rw [h10_3]; exact hQy
            have hmem4M : dm4 =⋆ MainMem cal3 ws3 u1Ws x31Ws u2Ws x32Ws startCyc
                (BitVec.ofNat 32 (m + 1 - 1)) R := by
              rw [show m + 1 - 1 = m by omega]
              dsimp only [jNext] at hmem4
              rw [hjn, List.set_cons_zero] at hmem4
              exact unSetFlag_mem hmem4
            refine ih _ cal3 ws3 (by omega) (by omega) hcal3L hws3L hOn3 hCl3 hQx3 hQy3
              (by vreg_norm; exact hsp3) hmem4M
              hFro4.2 hFro4.1 fun d' cal' ws' flag' hcal'L hws'L hOn' hCl' hAff' h11' hsp' hmem'
                hro' hF' => ?_
            have hAffF : jacToAff (jacPtOfSlots ws') =
                shamirAffLoop (evalWords32 u1Ws) (evalWords32 u2Ws) G_aff (.pt qx qy) (m + 1 + 1)
                  (jacToAff (jacPtOfSlots ws)) := by
              unfold shamirAffLoop; rw [← hAff3]; exact hAff'
            exact hcont d' cal' ws' flag' hcal'L hws'L hOn' hCl' hAffF (h11'.trans h11_3) hsp' hmem'
              hro' hF'
        -- Execute `get_naf_bit` for `u2` (`0xb02..0xb16`)
        refine verifyStep_aluRun (pc := 0xb02) (n := 2) (pcEnd := 0xb06)
          (ops := [(0xb02, .ADDI .x10 .x2 (.int64 484)), (0xb04, .ADDI .x11 .x2 (.int64 452))])
          (by decide) ?_
        refine verifyStep_lw (pc := 0xb06) (sz := 4) (rd := .x12) (rs1 := .x2) (off := 524)
          (v := BitVec.ofNat 32 j) (by decide)
          (by vreg_norm; rw [hsp2, show (0x0df0#32 : BitVec 32) +
            (524 : Int64).toBitVec.setWidth 32 = 0x0ffc#32 by decide]
              exact mainMem_hasFlag hmem2)
          (by vreg_norm; rw [hsp2]; decide) ?_
        refine verifyStep_jal (pc := 0xb0a) (sz := 2) (tgt := 0x878) (rd := .x1) (off := -658)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine eventually_verifyStep_join (get_naf_bit_spec (retPc := 0xb0c) (i := j)
          (x3Ptr := 0x0fd4#32) (uPtr := 0x0fb4#32) (x3Ws := x32Ws) (uWs := u2Ws)
          hx32L hu2L (by omega) hx32Eq (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by vreg_norm) (by vreg_norm; rw [hsp2]; decide)
          (by vreg_norm; rw [hsp2]; decide) (by vreg_norm)
          (mainMem_hasX32 hx32L hmem2) (mainMem_hasU2 hu2L hmem2)
          fun d2b hd2bm hsp2b ha0_2b => ?_)
        have hsp2b' : d2b.regs.get .x2 = 0x0df0#32 := by rw [hsp2b]; vreg_norm; exact hsp2
        refine verifyStep_beq (pc := 0xb0c) (sz := 2) (tgt := 0xb18) (rs1 := .x10) (rs2 := .x0)
          (off := 12) (by decide) (by decide) (by decide) (by decide) ?_
        rw [ha0_2b, RegFile.get_x0]
        have hmem2b := nafBit_mem (evalWords32 u2Ws) j
        by_cases hd2z : joyeYenNafBit (evalWords32 u2Ws) j = 0
        · rw [hd2z, ite_eq_left (by decide)]
          exact hAfterU2 d2b cal2 ws2 hcal2L hws2L hOn2 hCl2
            (by unfold shamirAffStep; dsimp only; rw [← hAff1, ← hAff2, hd2z, ite_eq_left rfl])
            h9_2 h10_2 h11_2 hsp2b' (hd2bm.symm ▸ hmem2) (hd2bm.symm ▸ hro2) (hd2bm.symm ▸ hF2)
        · have hneBv : BitVec.ofInt 32 (joyeYenNafBit (evalWords32 u2Ws) j) ≠ 0#32 := by
            rcases hmem2b with h | h | h
            · rw [h]; decide
            · exact absurd h hd2z
            · rw [h]; decide
          rw [ite_eq_right hneBv]
          refine verifyStep_aluRun (pc := 0xb0e) (n := 3) (pcEnd := 0xb16)
            (ops := [(0xb0e, .SLT .x12 .x10 .x0), (0xb12, .ADDI .x11 .x2 (.int64 288)),
              (0xb14, .ADD .x10 .x0 .x2)]) (by decide) ?_
          refine verifyStep_jal (pc := 0xb16) (sz := 2) (tgt := 0x940) (rd := .x1) (off := -470)
            (by decide) (by decide) (by decide) (by decide) ?_
          let nf2 : BitVec 32 :=
            if (BitVec.ofInt 32 (joyeYenNafBit (evalWords32 u2Ws) j)).slt 0#32 then 1#32 else 0#32
          have hnf2 : (nf2 ≠ 0#32) ↔ joyeYenNafBit (evalWords32 u2Ws) j < 0 := by
            dsimp only [nf2]
            rcases hmem2b with h | h | h
            · rw [h]; decide
            · exact absurd h hd2z
            · rw [h]; decide
          have hhasQ : MemHasWords d2b.dmem (0x0df0#32 + BitVec.ofNat 32 (32 * 9))
              (slotWords ws2 9 ++ slotWords ws2 10) := by
            rw [hd2bm]
            have h1 := memHasWords_slice (mainMem_hasWs hws2L hmem2) (by rw [hws2L]; decide)
              (off := 72) (len := 16) (by omega)
            have heq : (ws2.drop 72).take 16 = slotWords ws2 9 ++ slotWords ws2 10 := by
              apply List.ext_getElem (by simp [slotWords, hws2L])
              intro t ht _
              have ht16 : t < 16 := by simp [hws2L] at ht; exact ht
              by_cases h8 : t < 8
              · rw [List.getElem_append_left (by rw [slotWords_len hws2L (by decide)]; exact h8)]
                simp [slotWords]
              · rw [List.getElem_append_right (by rw [slotWords_len hws2L (by decide)]; omega)]
                simp [slotWords]; congr 1; omega
            rw [heq, show 4 * 72 = 32 * 9 by decide] at h1
            exact h1
          have hQx2 : toFp (evalWords32 (slotWords ws2 9)) * toFp p256RInv = toFp qx := by
            change slotM ws2 9 = toFp qx; unfold slotM slotVal; rw [h9_2]; exact hQx
          have hQy2 : toFp (evalWords32 (slotWords ws2 10)) * toFp p256RInv = toFp qy := by
            change slotM ws2 10 = toFp qy; unfold slotM slotVal; rw [h10_2]; exact hQy
          refine eventually_verifyStep_join (point_add_aff_ws_spec (retPc := 0xb18) (sp :=
            0x0df0#32)
            (wsPtr := 0x0df0#32) (ptPtr := 0x0df0#32 + BitVec.ofNat 32 (32 * 9)) (negFlag := nf2)
            (qxWs := slotWords ws2 9) (qyWs := slotWords ws2 10) hws2L
            (slotWords_len hws2L (by decide)) (slotWords_len hws2L (by decide)) hcal2L
            (by decide) (by decide) hQon hQx2 hQy2 hOn2 hCl2 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
            (Or.inl (by decide)) (Or.inl (by decide))
            (framePreserved_main_sub hF (by decide) (by decide))
            (framePreserved_main_sub hF (by decide) (by decide))
            (by vreg_norm) (by vreg_norm; exact hsp2b') (by vreg_norm; exact hsp2b')
            (by vreg_norm; rw [hsp2b']; decide) (by vreg_norm; rw [ha0_2b]; rfl)
            (hd2bm.symm ▸ hmem2) hhasQ (hd2bm.symm ▸ hro2) (hd2bm.symm ▸ hF2)
            fun d3 cal3 ws3 hcal3L hws3L hOn3 hCl3 hAff3 hs9 hs10 hs11 hsp3 hmem3 hro3 hF3 => ?_)
          have hStepEq : jacToAff (jacPtOfSlots ws3) =
              shamirAffStep G_aff (.pt qx qy) (jacToAff (jacPtOfSlots ws))
                (joyeYenNafBit (evalWords32 u1Ws) j) (joyeYenNafBit (evalWords32 u2Ws) j) := by
            unfold shamirAffStep; dsimp only
            rw [← hAff1, ← hAff2, ite_eq_right hd2z, hAff3]
            by_cases hlt : joyeYenNafBit (evalWords32 u2Ws) j < 0
            · rw [ite_eq_left (hnf2.mpr hlt), ite_eq_left hlt]
            · rw [ite_eq_right (fun h => hlt (hnf2.mp h)), ite_eq_right hlt]
          exact hAfterU2 d3 cal3 ws3 hcal3L hws3L hOn3 hCl3 hStepEq (hs9.trans h9_2)
            (hs10.trans h10_2) (hs11.trans h11_2) hsp3 hmem3 hro3 hF3
      -- Execute `get_naf_bit` for `u1` (`0xae6..0xb00`)
      refine verifyStep_aluRun (pc := 0xae6) (n := 2) (pcEnd := 0xaea)
        (ops := [(0xae6, .ADDI .x10 .x2 (.int64 416)), (0xae8, .ADDI .x11 .x2 (.int64 384))])
        (by decide) ?_
      refine verifyStep_lw (pc := 0xaea) (sz := 4) (rd := .x12) (rs1 := .x2) (off := 524)
        (v := BitVec.ofNat 32 j) (by decide)
        (by vreg_norm; rw [hsp1, show (0x0df0#32 : BitVec 32) +
          (524 : Int64).toBitVec.setWidth 32 = 0x0ffc#32 by decide]
            exact mainMem_hasFlag hmem1)
        (by vreg_norm; rw [hsp1]; decide) ?_
      refine verifyStep_jal (pc := 0xaee) (sz := 2) (tgt := 0x878) (rd := .x1) (off := -630)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (get_naf_bit_spec (retPc := 0xaf0) (i := j)
        (x3Ptr := 0x0f90#32) (uPtr := 0x0f70#32) (x3Ws := x31Ws) (uWs := u1Ws)
        hx31L hu1L (by omega) hx31Eq (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by vreg_norm) (by vreg_norm; rw [hsp1]; decide)
        (by vreg_norm; rw [hsp1]; decide) (by vreg_norm)
        (mainMem_hasX31 hx31L hmem1) (mainMem_hasU1 hu1L hmem1)
        fun d1b hd1bm hsp1b ha0_1b => ?_)
      have hsp1b' : d1b.regs.get .x2 = 0x0df0#32 := by rw [hsp1b]; vreg_norm; exact hsp1
      refine verifyStep_beq (pc := 0xaf0) (sz := 2) (tgt := 0xb02) (rs1 := .x10) (rs2 := .x0)
        (off := 18) (by decide) (by decide) (by decide) (by decide) ?_
      rw [ha0_1b, RegFile.get_x0]
      have hmem1b := nafBit_mem (evalWords32 u1Ws) j
      by_cases hd1z : joyeYenNafBit (evalWords32 u1Ws) j = 0
      · rw [hd1z, ite_eq_left (by decide)]
        exact hAfterU1 d1b cal1 ws1 hcal1L hws1L hOn1 hCl1 (by rw [ite_eq_left hd1z])
          h9_1 h10_1 h11_1 hsp1b' (hd1bm.symm ▸ hmem1) (hd1bm.symm ▸ hro1) (hd1bm.symm ▸ hF1)
      · have hneBv : BitVec.ofInt 32 (joyeYenNafBit (evalWords32 u1Ws) j) ≠ 0#32 := by
          rcases hmem1b with h | h | h
          · rw [h]; decide
          · exact absurd h hd1z
          · rw [h]; decide
        rw [ite_eq_right hneBv]
        refine verifyStep_alu (pc := 0xaf2) (sz := 4) (op := .SLT .x12 .x10 .x0) (by decide) rfl ?_
        refine verifyStep_la (pc := 0xaf6) (rd := .x11) (addr := 0x0ce4#32) (hi := 0) (lo := 494)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine verifyStep_alu (pc := 0xafe) (sz := 2) (op := .ADD .x10 .x0 .x2) (by decide) rfl ?_
        refine verifyStep_jal (pc := 0xb00) (sz := 2) (tgt := 0x940) (rd := .x1) (off := -448)
          (by decide) (by decide) (by decide) (by decide) ?_
        let nf1 : BitVec 32 :=
          if (BitVec.ofInt 32 (joyeYenNafBit (evalWords32 u1Ws) j)).slt 0#32 then 1#32 else 0#32
        have hnf1 : (nf1 ≠ 0#32) ↔ joyeYenNafBit (evalWords32 u1Ws) j < 0 := by
          dsimp only [nf1]
          rcases hmem1b with h | h | h
          · rw [h]; decide
          · exact absurd h hd1z
          · rw [h]; decide
        refine eventually_verifyStep_join (point_add_aff_ws_spec (retPc := 0xb02) (sp := 0x0df0#32)
          (wsPtr := 0x0df0#32) (ptPtr := 0x0ce4#32) (negFlag := nf1)
          (qxWs := tbl1cGxWords) (qyWs := tbl1cGyWords) hws1L (by decide) (by decide) hcal1L
          (by decide) (by decide) hGon hGxM hGyM hOn1 hCl1 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
          (Or.inr (by decide)) (Or.inr (by decide))
          (framePreserved_main_sub hF (by decide) (by decide))
          (framePreserved_main_sub hF (by decide) (by decide))
          (by vreg_norm) (by vreg_norm; exact hsp1b') (by vreg_norm; exact hsp1b')
          (by vreg_norm) (by vreg_norm; rw [ha0_1b]; rfl) (hd1bm.symm ▸ hmem1)
          (hasVerifyRodata_tbl1cG (hd1bm.symm ▸ hro1)) (hd1bm.symm ▸ hro1) (hd1bm.symm ▸ hF1)
          fun d2 cal2 ws2 hcal2L hws2L hOn2 hCl2 hAff2 hs9 hs10 hs11 hsp2 hmem2 hro2 hF2 => ?_)
        have hU1Eq : jacToAff (jacPtOfSlots ws2) =
            (if joyeYenNafBit (evalWords32 u1Ws) j = 0 then jacToAff (jacPtOfSlots ws1)
             else affAdd (jacToAff (jacPtOfSlots ws1))
               (if joyeYenNafBit (evalWords32 u1Ws) j < 0 then affNeg G_aff else G_aff)) := by
          rw [ite_eq_right hd1z, hAff2]
          by_cases hlt : joyeYenNafBit (evalWords32 u1Ws) j < 0
          · rw [ite_eq_left (hnf1.mpr hlt), ite_eq_left hlt]; rfl
          · rw [ite_eq_right (fun h => hlt (hnf1.mp h)), ite_eq_right hlt]; rfl
        exact hAfterU1 d2 cal2 ws2 hcal2L hws2L hOn2 hCl2 hU1Eq (hs9.trans h9_1)
          (hs10.trans h10_1) (hs11.trans h11_1) hsp2 hmem2 hro2 hF2
    -- Execute Step A: check `is_zero8(sp+64)` and conditionally run `prog_dbl` (`0xad4..0xae4`)
    refine verifyStep_alu (pc := 0xad4) (sz := 2) (op := .ADDI .x10 .x2 (.int64 64))
      (by decide) rfl ?_
    refine verifyStep_jal (pc := 0xad6) (sz := 2) (tgt := 0x51e) (rd := .x1) (off := -1464)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (is_zero8_spec (retPc := 0xad8)
      (base := 0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (xs := slotWords ws 2)
      (slotWords_len hwsL (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by vreg_norm) (by vreg_norm; rw [hsp]; decide) (mainMem_hasSlot hwsL hmem 2 (by decide))
      fun d0 hd0m hlp0 ha0_0 => ?_)
    have hsp0 : d0.regs.get .x2 = 0x0df0#32 := by rw [hlp0.1]; vreg_norm; exact hsp
    refine verifyStep_bne (pc := 0xad8) (sz := 2) (tgt := 0xae6) (rs1 := .x10) (rs2 := .x0)
      (off := 14) (by decide) (by decide) (by decide) (by decide) ?_
    rw [ha0_0, RegFile.get_x0]
    by_cases hZ0 : slotVal ws 2 = 0
    · rw [ite_eq_left (by exact hZ0 : evalWords32 (slotWords ws 2) = 0),
        ite_eq_left (by decide : 1#32 ≠ 0#32)]
      have hInf : jacToAff (jacPtOfSlots ws) = .inf := by
        unfold jacToAff
        have hm0 : slotM ws 2 = 0 := slotM_eq_zero_iff.mpr (by rw [hZ0]; rfl)
        simp [jacPtOfSlots, hm0]
      exact hAfterDbl d0 calStk ws hcalL hwsL hOn hCl (by rw [hInf]; rfl) rfl rfl rfl hsp0
        (hd0m.symm ▸ hmem) (hd0m.symm ▸ hro) (hd0m.symm ▸ hFd)
    · rw [ite_eq_right (by exact hZ0 : evalWords32 (slotWords ws 2) ≠ 0),
        ite_eq_right (fun h => h rfl)]
      have hZneM : slotM ws 2 ≠ 0 := fun h0 => by
        have hm := slotM_eq_zero_iff.mp h0
        rcases hCl with h | h <;> contradiction
      refine verifyStep_la (pc := 0xada) (rd := .x10) (addr := 0x0bb0#32) (hi := 0) (lo := 214)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine verifyStep_alu (pc := 0xae2) (sz := 2) (op := .ADD .x11 .x0 .x2) (by decide) rfl ?_
      refine verifyStep_jal (pc := 0xae4) (sz := 2) (tgt := 0x8d4) (rd := .x1) (off := -528)
        (by decide) (by decide) (by decide) (by decide) ?_
      have hmemDbl : d0.dmem =⋆ WordsAt (0x0df0#32 - 96#32) (calStk.drop 4) ⋆
          (WordsAt 0x0df0#32 ws ⋆
            (WordsAt 0x0d80#32 (calStk.take 4) ⋆
              MainTail u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R)) := by
        have hm : d0.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j)
          R :=
          hd0m.symm ▸ hmem
        rw [mainMem_eq_tail, calStk_split hcalL 24 (by decide)] at hm
        simp only [show BitVec.ofNat 32 (4 * 24) = 96#32 by decide,
          show 28 - 24 = 4 by decide, Std.ExtHashMap.sep_assoc] at hm
        have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 4))
          (WordsAt (0x0df0#32 - 96#32) (calStk.drop 4))
          (WordsAt 0x0df0#32 ws ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R)
        have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 4))
          (WordsAt 0x0df0#32 ws) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R)
        rw [c1, c2] at hm
        exact hm
      refine eventually_verifyStep_join (exec_ops_spec (retPc := 0xae6) (hs := progDblHalfs)
        (fr := fun _ => false) progDbl_valid (by simp [hcalL]) hwsL (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (framePreserved_main_sub hF (by decide) (by decide))
        (framePreserved_main_sub hF (by decide) (by decide)) (fun _ hf => by cases hf)
        (by vreg_norm) (by vreg_norm; exact hsp0) (by vreg_norm) (by vreg_norm; exact hsp0)
        hmemDbl (hasVerifyRodata_progDbl (hd0m.symm ▸ hro)) (hd0m.symm ▸ hro) (hd0m.symm ▸ hFd)
        fun d1 stk1 ws1 hstk1L hws1L hM1 _ hTouch1 hsp1 hmem1 hro1 hF1 => ?_)
      let cal1 := calStk.take 4 ++ stk1
      have hcal1L : cal1.length = 28 := by simp [cal1, hcalL, hstk1L]
      have hmem1M : d1.dmem =⋆ MainMem cal1 ws1 u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j)
        R := by
        rw [mainMem_eq_tail, calStk_split hcal1L 24 (by decide)]
        have htk : cal1.take 4 = calStk.take 4 := by
          dsimp only [cal1]; rw [List.take_append_of_le_length (by simp [hcalL]),
            List.take_of_length_le (by simp [hcalL])]
        have hdr : cal1.drop 4 = stk1 := by
          dsimp only [cal1]; rw [List.drop_append, List.drop_of_length_le (by simp [hcalL]),
            List.nil_append, List.length_take_of_le (by omega : 4 ≤ calStk.length),
            Nat.sub_self, List.drop_zero]
        rw [show 28 - 24 = 4 by decide, show BitVec.ofNat 32 (4 * 24) = 96#32 by decide, htk, hdr]
        have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws1)
          (WordsAt 0x0d80#32 (calStk.take 4))
          (MainTail u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R)
        have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 96#32) stk1)
          (WordsAt 0x0d80#32 (calStk.take 4))
          (WordsAt 0x0df0#32 ws1 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc (BitVec.ofNat 32 j) R)
        rw [c1, c2, ← Std.ExtHashMap.sep_assoc (WordsAt 0x0d80#32 (calStk.take 4))] at hmem1
        exact hmem1
      have ⟨hD0, hD1, hD2⟩ := progDbl_jacDouble (fun t => slotM ws t.val)
      have ⟨hOn1, hCl1, hAff1⟩ := jacPtOfSlots_onCurve_double hOn hZneM
        ((hM1 0).trans hD0) ((hM1 1).trans hD1) ((hM1 2).trans hD2)
      exact hAfterDbl d1 cal1 ws1 hcal1L hws1L hOn1 hCl1 hAff1
        (hTouch1 9 progDbl_untouched.2.2.1) (hTouch1 10 progDbl_untouched.2.2.2.1)
        (hTouch1 11 progDbl_untouched.2.2.2.2) hsp1 hmem1M hro1 hF1

/-! ## 4. Phase 4 (`0xb26..0xb8e`): `cmp_x_coordinate` & Top-Level `main_pure_spec` -/

private theorem main_cmpx_attempt_spec {dC : MachineData 32}
    {calC ws wsC u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flC : BitVec 32}
    {r rx ry : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcalCL : calC.length = 28) (hwsCL : wsC.length = 96)
    (hZ0 : slotVal ws 2 % p256 ≠ 0) (hrxLt : rx < p256)
    (hAffEq : jacToAff (jacPtOfSlots ws) = .pt rx ry)
    (hrxMulZ2 : toFp rx * slotM ws 2 ^ 2 = slotM ws 0)
    (hfr0C : slotVal wsC 0 < p256) (hM0C : slotM wsC 0 = slotM ws 0)
    (hM2C : slotM wsC 2 = slotM ws 2) (h4C : slotWords wsC 4 = constR2pWords)
    (hrtryLt : slotVal wsC 11 < p256)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hspC : dC.regs.get .x2 = 0x0df0#32)
    (hmC : dC.dmem =⋆ MainMem calC wsC u1Ws x31Ws u2Ws x32Ws startCyc flC R)
    (hroC : HasVerifyRodata dC.dmem) (hFC : F dC.dmem)
    (hOkImp : rx = slotVal wsC 11 → rx % n256 = r)
    (hpost : ∀ (d' : MachineData 32) (cal' ws' : List (BitVec 32)) (flag' : BitVec 32),
      cal'.length = 28 → ws'.length = 96 →
      d'.regs.get .x2 = 0x0df0#32 →
      d'.regs.get .x10 = (match jacToAff (jacPtOfSlots ws) with
        | .inf => 0#32
        | .pt x _ => if x % n256 = r then 1#32 else 0#32) →
      (d'.dmem =⋆ MainMem cal' ws' u1Ws x31Ws u2Ws x32Ws startCyc flag' R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat 0xb8e⟩)
    (hNoCont : ∀ (dN : MachineData 32) (calN wsN : List (BitVec 32)),
      calN.length = 28 → wsN.length = 96 →
      rx ≠ slotVal wsC 11 →
      slotWords wsN 0 = slotWords wsC 0 → slotWords wsN 2 = slotWords wsC 2 →
      slotWords wsN 4 = slotWords wsC 4 → slotWords wsN 11 = slotWords wsC 11 →
      dN.regs.get .x2 = 0x0df0#32 →
      (dN.dmem =⋆ MainMem calN wsN u1Ws x31Ws u2Ws x32Ws startCyc flC R) →
      HasVerifyRodata dN.dmem → F dN.dmem →
      Eventually verifyStep post ⟨dN, Int64.ofNat 0xb60⟩) :
    Eventually verifyStep post ⟨dC, Int64.ofNat 0xb4c⟩ := by
  refine verifyStep_la (pc := 0xb4c) (rd := .x10) (addr := 0x0c04#32) (hi := 0) (lo := 184)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_alu (pc := 0xb54) (sz := 2) (op := .ADD .x11 .x0 .x2) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0xb56) (sz := 2) (tgt := 0x8d4) (rd := .x1) (off := -642)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemCmpx : dC.dmem =⋆ WordsAt (0x0df0#32 - 96#32) (calC.drop 4) ⋆
      (WordsAt 0x0df0#32 wsC ⋆
        (WordsAt 0x0d80#32 (calC.take 4) ⋆
          MainTail u1Ws x31Ws u2Ws x32Ws startCyc flC R)) := by
    have hm := hmC
    rw [mainMem_eq_tail, calStk_split hcalCL 24 (by decide)] at hm
    simp only [show BitVec.ofNat 32 (4 * 24) = 96#32 by decide,
      show 28 - 24 = 4 by decide, Std.ExtHashMap.sep_assoc] at hm
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calC.take 4))
      (WordsAt (0x0df0#32 - 96#32) (calC.drop 4))
      (WordsAt 0x0df0#32 wsC ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flC R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calC.take 4))
      (WordsAt 0x0df0#32 wsC) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flC R)
    rw [c1, c2] at hm
    exact hm
  refine eventually_verifyStep_join (exec_ops_spec (retPc := 0xb58) (hs := progCmpxHalfs)
    (fr := fun _ => false) progCmpx_valid (by simp [hcalCL]) hwsCL (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (framePreserved_main_sub hF (by decide) (by decide))
    (framePreserved_main_sub hF (by decide) (by decide)) (fun _ hf => by cases hf)
    (by vreg_norm) (by vreg_norm; exact hspC) (by vreg_norm) (by vreg_norm; exact hspC)
    hmemCmpx (hasVerifyRodata_progCmpx hroC) hroC hFC
    fun dA stkA wsA hstkAL hwsAL hMA hFrA hTouchA hspA hmemA hroA hFA => ?_)
  let calA := calC.take 4 ++ stkA
  have hcalAL : calA.length = 28 := by simp [calA, hcalCL, hstkAL]
  have hmemAM : dA.dmem =⋆ MainMem calA wsA u1Ws x31Ws u2Ws x32Ws startCyc flC R := by
    rw [mainMem_eq_tail, calStk_split hcalAL 24 (by decide)]
    have htk : calA.take 4 = calC.take 4 := by
      dsimp only [calA]; rw [List.take_append_of_le_length (by simp [hcalCL]),
        List.take_of_length_le (by simp [hcalCL])]
    have hdr : calA.drop 4 = stkA := by
      dsimp only [calA]; rw [List.drop_append, List.drop_of_length_le (by simp [hcalCL]),
        List.nil_append, List.length_take_of_le (by omega : 4 ≤ calC.length),
        Nat.sub_self, List.drop_zero]
    rw [show 28 - 24 = 4 by decide, show BitVec.ofNat 32 (4 * 24) = 96#32 by decide, htk, hdr]
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 wsA)
      (WordsAt 0x0d80#32 (calC.take 4)) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flC R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 96#32) stkA)
      (WordsAt 0x0d80#32 (calC.take 4))
      (WordsAt 0x0df0#32 wsA ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flC R)
    rw [c1, c2, ← Std.ExtHashMap.sep_assoc (WordsAt 0x0d80#32 (calC.take 4))] at hmemA
    exact hmemA
  refine verifyStep_aluRun (pc := 0xb58) (n := 2) (pcEnd := 0xb5c)
    (ops := [(0xb58, .ADDI .x10 .x2 (.int64 224)), (0xb5a, .ADD .x11 .x0 .x2)]) (by decide) ?_
  refine verifyStep_jal (pc := 0xb5c) (sz := 2) (tgt := 0x54a) (rd := .x1) (off := -1554)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (eq8_spec (retPc := 0xb5e)
    (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 7)) (b := 0x0df0#32)
    (xs := slotWords wsA 7) (ys := slotWords wsA 0)
    (slotWords_len hwsAL (by decide)) (slotWords_len hwsAL (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by vreg_norm) (by vreg_norm; rw [hspA]; decide) (by vreg_norm; exact hspA)
    (mainMem_hasSlot hwsAL hmemAM 7 (by decide))
    (by simpa using mainMem_hasSlot hwsAL hmemAM 0 (by decide))
    fun dB hdBm hlpB ha0_B => ?_)
  have hspB : dB.regs.get .x2 = 0x0df0#32 := by rw [hlpB.1]; vreg_norm; exact hspA
  refine verifyStep_bne (pc := 0xb5e) (sz := 2) (tgt := 0xb8c) (rs1 := .x10) (rs2 := .x0)
    (off := 46) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_B, RegFile.get_x0]
  have hA0 : slotWords wsA 0 = slotWords wsC 0 := hTouchA 0 progCmpx_untouched.1
  have hA2 : slotWords wsA 2 = slotWords wsC 2 := hTouchA 2 progCmpx_untouched.2.2.1
  have hA4 : slotWords wsA 4 = slotWords wsC 4 := hTouchA 4 progCmpx_untouched.2.2.2.1
  have hA11 : slotWords wsA 11 = slotWords wsC 11 := hTouchA 11 progCmpx_untouched.2.2.2.2
  have hEqIff : evalWords32 (slotWords wsA 7) = evalWords32 (slotWords wsA 0) ↔
      rx = slotVal wsC 11 := by
    have hfr7 : slotVal wsA 7 < p256 := hFrA 7 progCmpx_frozen
    have hfr0A : slotVal wsA 0 < p256 := by unfold slotVal; rw [hA0]; exact hfr0C
    have h7M : slotM wsA 7 = toFp (slotVal wsC 11) * slotM ws 2 ^ 2 := by
      have hm7 := hMA 7
      rw [progCmpx_eval] at hm7
      change slotM wsA 7 = slotM wsC 11 * slotM wsC 4 * (slotM wsC 2 * slotM wsC 2) at hm7
      have h4M : slotM wsC 4 = toFp (2 ^ 256) := by
        unfold slotM slotVal; rw [h4C, evalWords32_constR2p]
        have h1 : toFp ((2 ^ 256 * 2 ^ 256) % p256) = toFp (2 ^ 256) * toFp (2 ^ 256) := by
          apply Fin.ext; change ((2 ^ 256 * 2 ^ 256) % p256) % p256 = _
          rw [Nat.mod_mod, Nat.mul_mod]; rfl
        rw [h1, Fin.mul_assoc]
        have hr : toFp (2 ^ 256) * toFp p256RInv = 1 := by
          apply Fin.ext; change ((2 ^ 256 % p256) * (p256RInv % p256)) % p256 = 1 % p256
          rw [← Nat.mul_mod]; exact p256R_mul_RInv
        rw [hr, Fin.mul_one]
      have h11M : slotM wsC 11 * slotM wsC 4 = toFp (slotVal wsC 11) := by
        rw [h4M]; unfold slotM; rw [Fin.mul_assoc]
        have hr : toFp p256RInv * toFp (2 ^ 256) = 1 := by
          rw [Fin.mul_comm]; apply Fin.ext
          change ((2 ^ 256 % p256) * (p256RInv % p256)) % p256 = 1 % p256
          rw [← Nat.mul_mod]; exact p256R_mul_RInv
        rw [hr, Fin.mul_one]
      rw [hm7, h11M, hM2C]; grobner
    have h0M : slotM wsA 0 = toFp rx * slotM ws 2 ^ 2 := by
      rw [hrxMulZ2]; unfold slotM slotVal at hM0C ⊢; rw [hA0]; exact hM0C
    have hZ2ne : slotM ws 2 ^ 2 ≠ 0 := by
      intro h0
      have hZne : slotM ws 2 ≠ 0 := fun hz => hZ0 (slotM_eq_zero_iff.mp hz)
      have h1 : slotM ws 2 * slotM ws 2 = 0 := by grobner
      exact hZne (fp_mul_cancel hZne (by rw [Fin.mul_zero]; exact h1))
    constructor
    · intro heq
      have hmEq : slotM wsA 7 = slotM wsA 0 := by unfold slotM slotVal; rw [heq]
      rw [h7M, h0M] at hmEq
      rw [Fin.mul_comm (toFp (slotVal wsC 11)), Fin.mul_comm (toFp rx)] at hmEq
      have hfEq := fp_mul_cancel hZ2ne hmEq.symm
      have hv := congrArg Fin.val hfEq
      rw [toFp_val_of_lt hrxLt, toFp_val_of_lt hrtryLt] at hv
      exact hv
    · intro hrxEq
      have hmEq : slotM wsA 7 = slotM wsA 0 := by rw [h7M, h0M, hrxEq]
      unfold slotM at hmEq
      rw [Fin.mul_comm (toFp (slotVal wsA 7)), Fin.mul_comm (toFp (slotVal wsA 0))] at hmEq
      have hfEq := fp_mul_cancel toFp_p256RInv_ne_zero hmEq
      have hv := congrArg Fin.val hfEq
      rw [toFp_val_of_lt hfr7, toFp_val_of_lt hfr0A] at hv
      exact hv
  by_cases heq70 : evalWords32 (slotWords wsA 7) = evalWords32 (slotWords wsA 0)
  · rw [ite_eq_left heq70, ite_eq_left (by decide : 1#32 ≠ 0#32)]
    refine verifyStep_alu (pc := 0xb8c) (sz := 2) (op := .ADDI .x10 .x0 (.int64 1))
      (by decide) rfl ?_
    have hrxMod := hOkImp (hEqIff.mp heq70)
    exact .done _ (hpost _ calA wsA flC hcalAL hwsAL (by vreg_norm; exact hspB)
      (by vreg_norm; rw [hAffEq]; dsimp only; rw [ite_eq_left hrxMod]; exact bv32_pos1)
      (hdBm.symm ▸ hmemAM) (hdBm.symm ▸ hroA) (hdBm.symm ▸ hFA))
  · rw [ite_eq_right heq70, ite_eq_right (fun h => h rfl)]
    exact hNoCont dB calA wsA hcalAL hwsAL (fun h => heq70 (hEqIff.mpr h)) hA0 hA2 hA4 hA11
      hspB (hdBm.symm ▸ hmemAM) (hdBm.symm ▸ hroA) (hdBm.symm ▸ hFA)

/-- Phase 4 of `main` (`0xb26..0xb8e`): checks `R ≠ ∞` and `R.x % n256 = r` via `prog_cmpx`
(trying `r` and, if `r + n256 < p256`, `r + n256`). -/
theorem main_cmpx_spec {d : MachineData 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {r : Nat} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcalL : calStk.length = 28) (hwsL : ws.length = 96)
    (hr1 : 1 ≤ r) (hrn : r < n256) (hRslot : slotVal ws 11 = r)
    (_hOn : (jacPtOfSlots ws).onCurve) (_hCl : Slot2Clean ws)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hsp : d.regs.get .x2 = 0x0df0#32)
    (hmem : d.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (cal' ws' : List (BitVec 32)) (flag' : BitVec 32),
      cal'.length = 28 → ws'.length = 96 →
      d'.regs.get .x2 = 0x0df0#32 →
      d'.regs.get .x10 = (match jacToAff (jacPtOfSlots ws) with
        | .inf => 0#32
        | .pt rx _ => if rx % n256 = r then 1#32 else 0#32) →
      (d'.dmem =⋆ MainMem cal' ws' u1Ws x31Ws u2Ws x32Ws startCyc flag' R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat 0xb8e⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0xb26⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroAll : FramePreserved 0x0d80#32 160 Fro :=
    framePreserved_and hF (framePreserved_rodata (by decide) (by decide))
  have hFroSub : ∀ (base : BitVec 32) (n : Nat),
      0x0d80 ≤ base.toNat → base.toNat + 4 * n ≤ 0x1000 → FramePreserved base n Fro :=
    fun base n h1 h2 => framePreserved_main_sub hFroAll h1 h2
  -- Freeze `Z` (`0xb26..0xb2a`)
  refine verifyStep_aluRun (pc := 0xb26) (n := 2) (pcEnd := 0xb2a)
    (ops := [(0xb26, .ADDI .x10 .x2 (.int64 64)), (0xb28, .ADD .x11 .x0 .x10)]) (by decide) ?_
  refine verifyStep_jal (pc := 0xb2a) (sz := 2) (tgt := 0x656) (rd := .x1) (off := -1236)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemS2 : d.dmem =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (slotWords ws 2) ⋆
      ((WordsAt 0x0df0#32 (ws.take 16) ⋆
        WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 3)) (ws.drop 24)) ⋆
        (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
    have hm := hmem
    rw [mainMem_eq_tail] at hm
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0df0#32 ws)
      (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    rw [c, wordsAt_ws_slice hwsL (by decide : 2 < 12), Std.ExtHashMap.sep_assoc] at hm
    exact hm
  refine eventually_verifyStep_join (fe_freeze_spec (retPc := 0xb2c)
    (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (slotWords_len hwsL (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (framePreserved_main_sub hF (by decide) (by decide)) (by vreg_norm)
    (by vreg_norm; rw [hsp]; decide) hmemS2 hro hFd
    fun d1 zFr hzFrL hzFrEq hsp1 _ hmem1 hro1 hF1 => ?_)
  have hsp1' : d1.regs.get .x2 = 0x0df0#32 := by rw [hsp1]; vreg_norm; exact hsp
  let ws1 := setSlotWords ws 2 zFr
  have hws1L : ws1.length = 96 := setSlotWords_len hwsL hzFrL (by decide)
  have hmem1M : d1.dmem =⋆ MainMem calStk ws1 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
    rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 2)) zFr),
      wordsAt_ws_rejoin hwsL hzFrL (by decide)] at hmem1
    rw [mainMem_eq_tail]
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws1) (WordsAt 0x0d80#32 calStk)
      (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    exact c ▸ hmem1
  have hws1_s2 : slotVal ws1 2 = slotVal ws 2 % p256 := by
    unfold slotVal ws1; rw [slotWords_setSlotWords hwsL hzFrL (by decide) (by decide),
      ite_eq_left rfl]
    exact hzFrEq
  have hws1_M2 : slotM ws1 2 = slotM ws 2 := by
    unfold slotM; rw [hws1_s2]
    have h1 : toFp (slotVal ws 2 % p256) = toFp (slotVal ws 2) := by
      apply Fin.ext; exact Nat.mod_mod _ _
    rw [h1]
  -- Check `is_zero8(sp+64)` (`0xb2c..0xb30`)
  refine verifyStep_alu (pc := 0xb2c) (sz := 2) (op :=
    .ADDI .x10 .x2 (.int64 64)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0xb2e) (sz := 2) (tgt := 0x51e) (rd := .x1) (off := -1552)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (is_zero8_spec (retPc := 0xb30)
    (base := 0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (xs := slotWords ws1 2)
    (slotWords_len hws1L (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by vreg_norm) (by vreg_norm; rw [hsp1']; decide) (mainMem_hasSlot hws1L hmem1M 2 (by decide))
    fun d2 hd2m hlp2 ha0_2 => ?_)
  have hsp2 : d2.regs.get .x2 = 0x0df0#32 := by rw [hlp2.1]; vreg_norm; exact hsp1'
  refine verifyStep_bne (pc := 0xb30) (sz := 2) (tgt := 0xb88) (rs1 := .x10) (rs2 := .x0)
    (off := 88) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_2, RegFile.get_x0]
  by_cases hZ0 : slotVal ws 2 % p256 = 0
  · have hZ10 : evalWords32 (slotWords ws1 2) = 0 := by
      change slotVal ws1 2 = 0; rw [hws1_s2]; exact hZ0
    rw [ite_eq_left hZ10, ite_eq_left (by decide : 1#32 ≠ 0#32)]
    have hInf : jacToAff (jacPtOfSlots ws) = .inf := by
      unfold jacToAff
      have hm0 : slotM ws 2 = 0 := slotM_eq_zero_iff.mpr hZ0
      simp [jacPtOfSlots, hm0]
    exact ret_invalid_step (hpost _ calStk ws1 flagW hcalL hws1L (by vreg_norm; exact hsp2)
      (by vreg_norm; rw [hInf]) (hd2m.symm ▸ hmem1M) (hd2m.symm ▸ hro1) (hd2m.symm ▸ hF1))
  · have hZ1ne : evalWords32 (slotWords ws1 2) ≠ 0 := by
      change slotVal ws1 2 ≠ 0; rw [hws1_s2]; exact hZ0
    rw [ite_eq_right hZ1ne, ite_eq_right (fun h => h rfl)]
    have hPzNe : (jacPtOfSlots ws).Z % p256 ≠ 0 := by
      intro hz0
      have hm0 : slotM ws 2 = 0 := by simpa [jacPtOfSlots,
        toFp_val_self] using toFp_eq_zero_iff.mpr hz0
      exact hZ0 (slotM_eq_zero_iff.mp hm0)
    let rx := fpMul (jacPtOfSlots ws).X (fpSqr (fpInv (jacPtOfSlots ws).Z))
    let ry := fpMul (jacPtOfSlots ws).Y
      (fpMul (fpSqr (fpInv (jacPtOfSlots ws).Z)) (fpInv (jacPtOfSlots ws).Z))
    have hAffEq : jacToAff (jacPtOfSlots ws) = .pt rx ry := jacToAff_eq_pair hPzNe
    have hrxLt : rx < p256 := Nat.mod_lt _ (by decide)
    have hrxMulZ2 : toFp rx * slotM ws 2 ^ 2 = slotM ws 0 := by
      have hzi : toFp (fpInv (jacPtOfSlots ws).Z) * slotM ws 2 = 1 := by
        have h1 := congrArg toFp (fpInv_mul_eq_one (a := (jacPtOfSlots ws).Z) hPzNe)
        rw [toFp_mul] at h1
        have h2 : toFp (jacPtOfSlots ws).Z = slotM ws 2 := toFp_val_self (slotM ws 2)
        rw [h2] at h1
        simpa [show toFp 1 = 1 by decide] using h1
      dsimp only [rx]
      simp only [toFp_mul, toFp_sqr]
      have hx0 : toFp (jacPtOfSlots ws).X = slotM ws 0 := toFp_val_self (slotM ws 0)
      rw [hx0]; grobner
    -- Freeze `X` (slot 0) (`0xb32..0xb36`)
    refine verifyStep_aluRun (pc := 0xb32) (n := 2) (pcEnd := 0xb36)
      (ops := [(0xb32, .ADD .x10 .x0 .x2), (0xb34, .ADD .x11 .x0 .x2)]) (by decide) ?_
    refine verifyStep_jal (pc := 0xb36) (sz := 2) (tgt := 0x656) (rd := .x1) (off := -1248)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemS0 : d2.dmem =⋆ WordsAt 0x0df0#32 (slotWords ws1 0) ⋆
        ((WordsAt 0x0df0#32 (ws1.take 0) ⋆
          WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 1)) (ws1.drop 8)) ⋆
          (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
      have hm : d2.dmem =⋆ MainMem calStk ws1 u1Ws x31Ws u2Ws x32Ws startCyc flagW R :=
        hd2m.symm ▸ hmem1M
      rw [mainMem_eq_tail] at hm
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0df0#32 ws1)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      rw [c, wordsAt_ws_slice hws1L (by decide : 0 < 12), Std.ExtHashMap.sep_assoc] at hm
      simpa using hm
    refine eventually_verifyStep_join (fe_freeze_spec (retPc := 0xb38) (dst := 0x0df0#32)
      (slotWords_len hws1L (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (framePreserved_main_sub hF (by decide) (by decide)) (by vreg_norm) (by vreg_norm; exact hsp2)
      hmemS0 (hd2m.symm ▸ hro1) (hd2m.symm ▸ hF1)
      fun d3 xFr hxFrL hxFrEq hsp3 _ hmem3 hro3 hF3 => ?_)
    have hsp3' : d3.regs.get .x2 = 0x0df0#32 := by rw [hsp3]; vreg_norm; exact hsp2
    let ws3 := setSlotWords ws1 0 xFr
    have hws3L : ws3.length = 96 := setSlotWords_len hws1L hxFrL (by decide)
    have hmem3M : d3.dmem =⋆ MainMem calStk ws3 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
      have hre := wordsAt_ws_rejoin (wsPtr := 0x0df0#32) hws1L hxFrL (by decide : 0 < 12)
      simp only [Nat.mul_zero, BitVec.add_zero] at hre
      rw [← Std.ExtHashMap.sep_assoc (WordsAt 0x0df0#32 xFr), hre] at hmem3
      rw [mainMem_eq_tail]
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws3) (WordsAt 0x0d80#32 calStk)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      exact c ▸ hmem3
    -- Copy `const_R2_p` into slot 4 (`0xb38..0xb44`) and set `524(sp) ← 1` (`0xb46..0xb48`)
    refine verifyStep_alu (pc := 0xb38) (sz := 2) (op := .ADDI .x10 .x2 (.int64 128))
      (by decide) rfl ?_
    refine verifyStep_la (pc := 0xb3a) (rd := .x11) (addr := 0x0c64#32) (hi := 0) (lo := 298)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_alu (pc := 0xb42) (sz := 2) (op := .ADDI .x12 .x0 (.int64 8))
      (by decide) rfl ?_
    refine verifyStep_jal (pc := 0xb44) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -1600)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemS4 : d3.dmem =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 4)) (slotWords ws3 4) ⋆
        ((WordsAt 0x0df0#32 (ws3.take 32) ⋆
          WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 5)) (ws3.drop 40)) ⋆
          (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
      have hm := hmem3M
      rw [mainMem_eq_tail] at hm
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0df0#32 ws3)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      rw [c, wordsAt_ws_slice hws3L (by decide : 4 < 12), Std.ExtHashMap.sep_assoc] at hm
      exact hm
    refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0xb46)
      (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 4)) (src := 0x0c64#32)
      (srcWs := constR2pWords) (by decide) (slotWords_len hws3L (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inr (by decide))) (hFroSub _ 8 (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; rw [hsp3']; decide) (by vreg_norm)
      (by vreg_norm; exact bv32_pos8) hmemS4 (hasVerifyRodata_constR2p hro3) ⟨hF3, hro3⟩
      fun d4 hlp4 hmem4 hFro4 => ?_)
    have hsp4 : d4.regs.get .x2 = 0x0df0#32 := by rw [hlp4.1]; vreg_norm; exact hsp3'
    let ws4 := setSlotWords ws3 4 constR2pWords
    have hws4L : ws4.length = 96 := setSlotWords_len hws3L (by decide) (by decide)
    have hmem4M : d4.dmem =⋆ MainMem calStk ws4 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
      rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 4)) constR2pWords),
        wordsAt_ws_rejoin hws3L (by decide) (by decide)] at hmem4
      rw [mainMem_eq_tail]
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws4) (WordsAt 0x0d80#32 calStk)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
      exact c ▸ hmem4
    refine verifyStep_alu (pc := 0xb46) (sz := 2) (op := .ADDI .x13 .x0 (.int64 1))
      (by decide) rfl ?_
    refine verifyStep_sw_wordsAt (pc := 0xb48) (sz := 4) (rs2 := .x13) (rs1 := .x2) (off := 524)
      (base := 0x0ffc#32) (ws := [flagW]) (i := 0) (by decide) (setFlag_mem hmem4M)
      (by simp) (by simp) (by vreg_norm; rw [hsp4]; decide) (by decide) ?_
    intro dm5 hdm5 hmem5
    have hx13_5 : (execAluOp 0xb46 d4.regs (.ADDI .x13 .x0 (.int64 1))).get .x13 = 1#32 := by
      vreg_norm; exact bv32_pos1
    rw [hx13_5] at hmem5
    have hFro5 := hdm5 ▸ framePreserved_idx_m (hFroSub 0x0ffc#32 1 (by decide) (by decide))
      (by decide) (by decide) hFro4
    have hCmpxOne := fun dC calC wsC flC hcalCL hwsCL hfr0C hM0C hM2C h4C hrtryLt hspC hmC
        hroC hFC hOkImp hNoCont =>
      main_cmpx_attempt_spec (dC := dC) (calC := calC) (wsC := wsC) (flC := flC) hcalCL hwsCL hZ0
        hrxLt hAffEq hrxMulZ2 hfr0C hM0C hM2C h4C hrtryLt hF hspC hmC hroC hFC hOkImp hpost hNoCont
    -- Initial workspace invariants at `0xb4c` (try 1: `r_try = r`)
    have hws4_0L : slotVal ws4 0 < p256 := by
      unfold slotVal ws4 ws3
      rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords hws1L hxFrL (by decide) (by decide), ite_eq_left rfl, hxFrEq]
      exact Nat.mod_lt _ (by decide)
    have hws4_M0 : slotM ws4 0 = slotM ws 0 := by
      unfold slotM slotVal ws4 ws3
      rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords hws1L hxFrL (by decide) (by decide), ite_eq_left rfl, hxFrEq]
      have h1 : evalWords32 (slotWords ws1 0) = slotVal ws 0 := by
        unfold slotVal ws1
        rw [slotWords_setSlotWords hwsL hzFrL (by decide) (by decide), ite_eq_right (by decide)]
      rw [h1]
      have h2 : toFp (slotVal ws 0 % p256) = toFp (slotVal ws 0) := by
        apply Fin.ext; exact Nat.mod_mod _ _
      rw [h2]; rfl
    have hws4_M2 : slotM ws4 2 = slotM ws 2 := by
      dsimp only [ws4, ws3]
      rw [slotM_setSlotWords hws3L (by decide) (by decide) (by decide), ite_eq_right (by decide),
        slotM_setSlotWords hws1L hxFrL (by decide) (by decide), ite_eq_right (by decide)]
      exact hws1_M2
    have hws4_4 : slotWords ws4 4 = constR2pWords := by
      dsimp only [ws4]
      rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide), ite_eq_left rfl]
    have hws4_11 : slotVal ws4 11 = r := by
      unfold slotVal ws4 ws3 ws1
      rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords hws1L hxFrL (by decide) (by decide), ite_eq_right (by decide),
        slotWords_setSlotWords hwsL hzFrL (by decide) (by decide), ite_eq_right (by decide)]
      exact hRslot
    have hnLtP : n256 < p256 := by decide
    refine hCmpxOne _ calStk ws4 1#32 hcalL hws4L hws4_0L hws4_M0 hws4_M2 hws4_4
      (by rw [hws4_11]; omega) (by vreg_norm; exact hsp4)
      (unSetFlag_mem (by simpa using hmem5)) hFro5.2 hFro5.1
      (fun h => by rw [h, hws4_11, Nat.mod_eq_of_lt hrn])
      fun d5 cal5 ws5 hcal5L hws5L hrxNeR h5_0 h5_2 h5_4 h5_11 hsp5 hmem5' hro5 hF5 => ?_
    -- Try 1 failed (`rx ≠ r`); reload `524(sp) = 1`, store `0`, compute `r + n256` (`0xb60..0xb86`)
    refine verifyStep_lw (pc := 0xb60) (sz := 4) (rd := .x13) (rs1 := .x2) (off := 524) (v := 1#32)
      (by decide)
      (by rw [hsp5, show (0x0df0#32 : BitVec 32) + (524 : Int64).toBitVec.setWidth 32 =
        0x0ffc#32 by decide]
          exact mainMem_hasFlag hmem5')
      (by rw [hsp5]; decide) ?_
    refine verifyStep_beq (pc := 0xb64) (sz := 2) (tgt := 0xb88) (rs1 := .x13) (rs2 := .x0)
      (off := 36) (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    rw [ite_eq_right (by decide : 1#32 ≠ 0#32)]
    refine verifyStep_sw_wordsAt (pc := 0xb66) (sz := 4) (rs2 := .x0) (rs1 := .x2) (off := 524)
      (base := 0x0ffc#32) (ws := [1#32]) (i := 0) (by decide) (setFlag_mem hmem5')
      (by simp) (by simp) (by vreg_norm; rw [hsp5]; decide) (by decide) ?_
    intro dm6 hdm6 hmem6
    rw [RegFile.get_x0] at hmem6
    have hFro6 := hdm6 ▸ framePreserved_idx_m (hFroSub 0x0ffc#32 1 (by decide) (by decide))
      (by decide) (by decide) ⟨hF5, hro5⟩
    have hmem6M : dm6 =⋆ MainMem cal5 ws5 u1Ws x31Ws u2Ws x32Ws startCyc 0#32 R :=
      unSetFlag_mem (by simpa using hmem6)
    refine verifyStep_aluRun (pc := 0xb6a) (n := 2) (pcEnd := 0xb6e)
      (ops := [(0xb6a, .ADDI .x10 .x2 (.int64 352)), (0xb6c, .ADD .x11 .x0 .x10)]) (by decide) ?_
    refine verifyStep_la (pc := 0xb6e) (rd := .x12) (addr := 0x0c44#32) (hi := 0) (lo := 214)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0xb76) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -1520)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hmemS11 : dm6 =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (slotWords ws5 11) ⋆
        ((WordsAt 0x0df0#32 (ws5.take 88) ⋆
          WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 12)) (ws5.drop 96)) ⋆
          (WordsAt 0x0d80#32 cal5 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc 0#32 R)) := by
      have hm := hmem6M
      rw [mainMem_eq_tail] at hm
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 cal5) (WordsAt 0x0df0#32 ws5)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc 0#32 R)
      rw [c, wordsAt_ws_slice hws5L (by decide : 11 < 12), Std.ExtHashMap.sep_assoc] at hm
      exact hm
    refine eventually_verifyStep_join (add8_spec (retPc := 0xb78)
      (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 11))
      (b := 0x0c44#32) (xs := slotWords ws5 11) (ys := constNWords)
      (slotWords_len hws5L (by decide)) (slotWords_len hws5L (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl rfl) (Or.inr (Or.inr (by decide))) (hFroSub _ 8 (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; rw [hsp5]; decide) (by vreg_norm; rw [hsp5]; decide)
      (by vreg_norm) hmemS11 hFro6 (mainMem_hasSlot hws5L hmem6M 11 (by decide))
      (hasVerifyRodata_constN hFro6.2)
      fun d7 rnOut cOut hrnOutL hcOut haddEq hlp7 ha0_7 hmem7 hFro7 => ?_)
    have hsp7 : d7.regs.get .x2 = 0x0df0#32 := by rw [hlp7.1]; vreg_norm; exact hsp5
    let ws7 := setSlotWords ws5 11 rnOut
    have hws7L : ws7.length = 96 := setSlotWords_len hws5L hrnOutL (by decide)
    have hmem7M : d7.dmem =⋆ MainMem cal5 ws7 u1Ws x31Ws u2Ws x32Ws startCyc 0#32 R := by
      rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) rnOut),
        wordsAt_ws_rejoin hws5L hrnOutL (by decide)] at hmem7
      rw [mainMem_eq_tail]
      have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws7) (WordsAt 0x0d80#32 cal5)
        (MainTail u1Ws x31Ws u2Ws x32Ws startCyc 0#32 R)
      exact c ▸ hmem7
    rw [evalWords32_constN, show evalWords32 (slotWords ws5 11) = r by
      change slotVal ws5 11 = r; unfold slotVal; rw [h5_11]; exact hws4_11] at haddEq
    have hrxModIff : rx % n256 = r ↔ rx = r + n256 := by
      have h2n := p256_lt_2n256
      have hrxNeR' : rx ≠ r := by rwa [hws4_11] at hrxNeR
      by_cases hltN : rx < n256
      · rw [Nat.mod_eq_of_lt hltN]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    refine verifyStep_bne (pc := 0xb78) (sz := 2) (tgt := 0xb88) (rs1 := .x10) (rs2 := .x0)
      (off := 16) (by decide) (by decide) (by decide) (by decide) ?_
    rw [ha0_7, RegFile.get_x0]
    by_cases hc0 : cOut = 0#32
    · rw [ite_eq_right (fun h => h hc0)]
      have hc0N : cOut.toNat = 0 := by rw [hc0]; rfl
      rw [hc0N, Nat.zero_mul, Nat.add_zero] at haddEq
      -- Check `r + n256 < p256` (`0xb7a..0xb86`)
      refine verifyStep_alu (pc := 0xb7a) (sz := 2) (op := .ADDI .x10 .x2 (.int64 352))
        (by decide) rfl ?_
      refine verifyStep_la (pc := 0xb7c) (rd := .x11) (addr := 0x0c24#32) (hi := 0) (lo := 168)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine verifyStep_jal (pc := 0xb84) (sz := 2) (tgt := 0x564) (rd := .x1) (off := -1568)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (lt8_spec (retPc := 0xb86)
        (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (b := 0x0c24#32)
        (xs := slotWords ws7 11) (ys := constPWords) (slotWords_len hws7L (by decide)) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by vreg_norm) (by vreg_norm; rw [hsp7]; decide) (by vreg_norm)
        (mainMem_hasSlot hws7L hmem7M 11 (by decide)) (hasVerifyRodata_constP hFro7.2)
        fun d8 hd8m hlp8 ha0_8 => ?_)
      have hsp8 : d8.regs.get .x2 = 0x0df0#32 := by rw [hlp8.1]; vreg_norm; exact hsp7
      have hws7_11 : slotVal ws7 11 = r + n256 := by
        unfold slotVal ws7
        rw [slotWords_setSlotWords hws5L hrnOutL (by decide) (by decide), ite_eq_left rfl, haddEq]
      refine verifyStep_bne (pc := 0xb86) (sz := 2) (tgt := 0xb4c) (rs1 := .x10) (rs2 := .x0)
        (off := -58) (by decide) (by decide) (by decide) (by decide) ?_
      rw [ha0_8, RegFile.get_x0, evalWords32_constP, show evalWords32 (slotWords ws7 11) = r +
        n256 from hws7_11]
      by_cases hrnLtP : r + n256 < p256
      · rw [ite_eq_left hrnLtP, ite_eq_left (by decide : 1#32 ≠ 0#32)]
        have h7_0 : slotWords ws7 0 = slotWords ws4 0 := by
          dsimp only [ws7]; rw [slotWords_setSlotWords hws5L hrnOutL (by decide) (by decide),
            ite_eq_right (by decide), h5_0]
        have h7_2 : slotWords ws7 2 = slotWords ws4 2 := by
          dsimp only [ws7]; rw [slotWords_setSlotWords hws5L hrnOutL (by decide) (by decide),
            ite_eq_right (by decide), h5_2]
        have h7_4 : slotWords ws7 4 = constR2pWords := by
          dsimp only [ws7]; rw [slotWords_setSlotWords hws5L hrnOutL (by decide) (by decide),
            ite_eq_right (by decide), h5_4, hws4_4]
        refine hCmpxOne d8 cal5 ws7 0#32 hcal5L hws7L
          (by unfold slotVal; rw [h7_0]; exact hws4_0L)
          (by unfold slotM slotVal; rw [h7_0]; exact hws4_M0)
          (by unfold slotM slotVal; rw [h7_2]; exact hws4_M2) h7_4
          (by rw [hws7_11]; exact hrnLtP) hsp8 (hd8m.symm ▸ hmem7M)
          (hd8m.symm ▸ hFro7.2) (hd8m.symm ▸ hFro7.1)
          (fun h => hrxModIff.mpr (by rwa [hws7_11] at h))
          fun d9 cal9 ws9 hcal9L hws9L hrxNeRN _ _ _ _ hsp9 hmem9 hro9 hF9 => ?_
        refine verifyStep_lw (pc := 0xb60) (sz := 4) (rd := .x13) (rs1 := .x2) (off := 524) (v :=
          0#32)
          (by decide)
          (by rw [hsp9, show (0x0df0#32 : BitVec 32) + (524 : Int64).toBitVec.setWidth 32 =
            0x0ffc#32 by decide]
              exact mainMem_hasFlag hmem9)
          (by rw [hsp9]; decide) ?_
        refine verifyStep_beq (pc := 0xb64) (sz := 2) (tgt := 0xb88) (rs1 := .x13) (rs2 := .x0)
          (off := 36) (by decide) (by decide) (by decide) (by decide) ?_
        vreg_norm
        have hneMod : rx % n256 ≠ r := fun h => hrxNeRN (by rw [hws7_11]; exact hrxModIff.mp h)
        exact ret_invalid_step (hpost _ cal9 ws9 0#32 hcal9L hws9L (by vreg_norm; exact hsp9)
          (by vreg_norm; rw [hAffEq]; dsimp only; rw [ite_eq_right hneMod]) hmem9 hro9 hF9)
      · rw [ite_eq_right hrnLtP, ite_eq_right (fun h => h rfl)]
        have hneMod : rx % n256 ≠ r := fun h => by have := hrxModIff.mp h; omega
        exact ret_invalid_step (hpost _ cal5 ws7 0#32 hcal5L hws7L (by vreg_norm; exact hsp8)
          (by vreg_norm; rw [hAffEq]; dsimp only; rw [ite_eq_right hneMod]) (hd8m.symm ▸ hmem7M)
          (hd8m.symm ▸ hFro7.2) (hd8m.symm ▸ hFro7.1))
    · rw [ite_eq_left hc0]
      have hc1 : 1 ≤ cOut.toNat := by
        by_cases h0 : cOut.toNat = 0
        · exact absurd (BitVec.eq_of_toNat_eq h0) hc0
        · omega
      have hneMod : rx % n256 ≠ r := fun h => by
        have := hrxModIff.mp h
        have hp256 : p256 < 2 ^ 256 := p256_lt_pow256
        omega
      exact ret_invalid_step (hpost _ cal5 ws7 0#32 hcal5L hws7L (by vreg_norm; exact hsp7)
        (by vreg_norm; rw [hAffEq]; dsimp only; rw [ite_eq_right hneMod]) hmem7M hFro7.2 hFro7.1)

/-! ## 5. Complete Pure `main` Theorem (`0x9fe..0xb8e`) -/

/-- **Complete Pure `main` Theorem (`main_pure_spec`, `0x9fe..0xb8e`):**
Starting at `0x9fe` with `sp = 0x0df0#32`, 40 input words `(s, r, z, qx, qy)` in workspace slots
`6..10` and `startCyc` at `0x0ff8#32`, reaches `0xb8e` with `x2 = 0x0df0#32`, `startCyc` preserved
at `0x0ff8#32`, and `x10 = if BoringSsl.Ref.ecdsaP256VerifyFixed ... then 1#32 else 0#32`! -/
theorem main_pure_spec {d : MachineData 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcalL : calStk.length = 28) (hwsL : ws.length = 96)
    (hu1L : u1Ws.length = 8) (hx31L : x31Ws.length = 9)
    (hu2L : u2Ws.length = 8) (hx32L : x32Ws.length = 9)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hsp : d.regs.get .x2 = 0x0df0#32)
    (hmem : d.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (cal' ws' u1' x31' u2' x32' : List (BitVec 32))
        (flag' : BitVec 32),
      cal'.length = 28 → ws'.length = 96 →
      u1'.length = 8 → x31'.length = 9 → u2'.length = 8 → x32'.length = 9 →
      d'.regs.get .x2 = 0x0df0#32 →
      d'.regs.get .x10 = (if ecdsaP256VerifyFixed
          (ecdsaP256EncodePubSec1 (slotVal ws 9) (slotVal ws 10))
          (ecdsaNatToBe32 (slotVal ws 8))
          (ecdsaNatToBe32 (slotVal ws 7) ++ ecdsaNatToBe32 (slotVal ws 6))
        then 1#32 else 0#32) →
      (d'.dmem =⋆ MainMem cal' ws' u1' x31' u2' x32' startCyc flag' R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat 0xb8e⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x9fe⟩ := by
  have hRef := verify1Bio_eq_ecdsaP256VerifyFixed
    (s := slotVal ws 6) (r := slotVal ws 7) (z := slotVal ws 8)
    (qx := slotVal ws 9) (qy := slotVal ws 10)
    (evalWords32_8_lt (slotWords_len hwsL (by decide)))
    (evalWords32_8_lt (slotWords_len hwsL (by decide)))
    (evalWords32_8_lt (slotWords_len hwsL (by decide)))
    (evalWords32_8_lt (slotWords_len hwsL (by decide)))
    (evalWords32_8_lt (slotWords_len hwsL (by decide)))
  dsimp only at hRef
  refine main_check_inputs_spec hcalL hwsL hF hsp hmem hro hFd ?_ ?_
  · intro d' cal' ws' hcal'L hws'L hBad hsp' hx10' hmem' hro' hF'
    have hResF : ecdsaP256VerifyFixed
        (ecdsaP256EncodePubSec1 (slotVal ws 9) (slotVal ws 10))
        (ecdsaNatToBe32 (slotVal ws 8))
        (ecdsaNatToBe32 (slotVal ws 7) ++ ecdsaNatToBe32 (slotVal ws 6)) = false := by
      rw [← hRef, hBad]; rfl
    exact hpost d' cal' ws' u1Ws x31Ws u2Ws x32Ws flagW hcal'L hws'L hu1L hx31L hu2L hx32L
      hsp' (by rw [hResF]; exact hx10') hmem' hro' hF'
  · intro d1 cal1 ws1 hcal1L hws1L hr1 hrn hs1 hsn hQon h6 h8 h11 h9M h10M hsp1 hmem1 hro1 hF1
    refine main_scalars_spec hcal1L hws1L hu1L hx31L hu2L hx32L hr1 hrn hs1 hsn
      (by unfold slotVal; rw [h6]) (by unfold slotVal; rw [h8]) (by unfold slotVal; rw [h11])
      h9M h10M hF hsp1 hmem1 hro1 hF1 ?_
    intro d2 cal2 ws2 u1' x31' u2' x32' hcal2L hws2L hu1'L hx31'L hu2'L hx32'L hu1Eq hx31Eq
      hu2Eq hx32Eq hOn2 hCl2 hInf2 h2_9 h2_10 h2_11 hsp2 hmem2 hro2 hF2
    refine main_shamir_loop_spec hu1'L hx31'L hu2'L hx32'L hx31Eq hx32Eq hQon hF
      257 d2 cal2 ws2 (by decide) (by decide) hcal2L hws2L hOn2 hCl2
      (by unfold slotM slotVal; rw [h2_9]; exact h9M)
      (by unfold slotM slotVal; rw [h2_10]; exact h10M) hsp2 hmem2 hro2 hF2 ?_
    intro d3 cal3 ws3 flag3 hcal3L hws3L hOn3 hCl3 hAff3 h3_11 hsp3 hmem3 hro3 hF3
    refine main_cmpx_spec hcal3L hws3L hr1 hrn
      (by unfold slotVal; rw [h3_11, h2_11, h11]) hOn3 hCl3 hF hsp3 hmem3 hro3 hF3 ?_
    intro d4 cal4 ws4 flag4 hcal4L hws4L hsp4 hx10_4 hmem4 hro4 hF4
    have hOk : (decide (1 ≤ slotVal ws 7 ∧ slotVal ws 7 < n256 ∧
        1 ≤ slotVal ws 6 ∧ slotVal ws 6 < n256) &&
        ecdsaP256OnCurveB (slotVal ws 9) (slotVal ws 10)) = true := by
      have hOnB : ecdsaP256OnCurveB (slotVal ws 9) (slotVal ws 10) = true := by
        unfold ecdsaP256OnCurveB; exact decide_eq_true hQon
      rw [decide_eq_true ⟨hr1, hrn, hs1, hsn⟩, hOnB]; rfl
    rw [hOk, ite_eq_left rfl] at hRef
    rw [hInf2, hu1Eq, hu2Eq] at hAff3
    rw [hAff3] at hx10_4
    refine hpost d4 cal4 ws4 u1' x31' u2' x32' flag4 hcal4L hws4L hu1'L hx31'L hu2'L hx32'L
      hsp4 ?_ hmem4 hro4 hF4
    rw [hx10_4, ← hRef]
    change (match shamirAffLoop (ordMul (slotVal ws 8 % n256) (ordInvChain (slotVal ws 6)))
        (ordMul (slotVal ws 7) (ordInvChain (slotVal ws 6))) G_aff
        (.pt (slotVal ws 9) (slotVal ws 10)) 257 .inf with
      | .inf => 0#32
      | .pt rx _ => if rx % n256 = slotVal ws 7 then 1#32 else 0#32) = _
    cases shamirAffLoop (ordMul (slotVal ws 8 % n256) (ordInvChain (slotVal ws 6)))
        (ordMul (slotVal ws 7) (ordInvChain (slotVal ws 6))) G_aff
        (.pt (slotVal ws 9) (slotVal ws 10)) 257 .inf with
    | inf => rfl
    | pt rx _ => by_cases hrx : rx % n256 = slotVal ws 7 <;> simp [hrx]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
