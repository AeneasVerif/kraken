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

local instance : Std.Associative (α := Mem 32 → Prop) (· ⋆ ·) :=
  ⟨Std.ExtHashMap.sep_assoc⟩

local instance : Std.Commutative (α := Mem 32 → Prop) (· ⋆ ·) :=
  ⟨Std.ExtHashMap.sep_comm⟩

local macro "vjal " pc:term "," sz:term "," tgt:term "," rd:term "," off:term : tactic =>
  `(tactic| refine verifyStep_jal (pc := $pc) (sz := $sz) (tgt := $tgt) (rd := $rd) (off := $off)
    (by decide) (by decide) (by decide) (by decide) ?_)

local macro "vla " pc:term "," rd:term "," addr:term "," hi:term "," lo:term : tactic =>
  `(tactic| refine verifyStep_la (pc := $pc) (rd := $rd) (addr := $addr) (hi := $hi) (lo := $lo)
    (by decide) (by decide) (by decide) (by decide) ?_)

local macro "vbne " pc:term "," sz:term "," tgt:term "," r1:term "," r2:term "," off:term :
    tactic =>
  `(tactic| refine verifyStep_bne (pc := $pc) (sz := $sz) (tgt := $tgt) (rs1 := $r1) (rs2 := $r2)
    (off := $off) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "vbeq " pc:term "," sz:term "," tgt:term "," r1:term "," r2:term "," off:term :
    tactic =>
  `(tactic| refine verifyStep_beq (pc := $pc) (sz := $sz) (tgt := $tgt) (rs1 := $r1) (rs2 := $r2)
    (off := $off) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "vbge " pc:term "," sz:term "," tgt:term "," r1:term "," r2:term "," off:term :
    tactic =>
  `(tactic| refine verifyStep_bge (pc := $pc) (sz := $sz) (tgt := $tgt) (rs1 := $r1) (rs2 := $r2)
    (off := $off) (by decide) (by decide) (by decide) (by decide) ?_)

local macro "valu " pc:term "," sz:term "," op:term : tactic =>
  `(tactic| refine verifyStep_alu (pc := $pc) (sz := $sz) (op := $op) (by decide) rfl ?_)

local macro "valurun " pc:term "," n:term "," pcEnd:term "," ops:term : tactic =>
  `(tactic| refine verifyStep_aluRun (pc := $pc) (n := $n) (pcEnd := $pcEnd) (ops := $ops)
    (by decide) ?_)

@[expose] public section

/-! ## 1. Modular Arithmetic & Workspace Framing Helpers -/

private def n256RInv : Nat :=
  0x60d066334905c1e907f8b6041e607725badef3e243566fafce1bc8f79c197c79

private theorem pow256_mul_n256RInv : (2 ^ 256 * n256RInv) % n256 = 1 := by decide

private theorem mod_n256_cancel_pow256 {a b : Nat}
    (h : (a * 2 ^ 256) % n256 = (b * 2 ^ 256) % n256) : a % n256 = b % n256 := by
  have h1 := congrArg (fun x => (x * n256RInv) % n256) h
  simpa only [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod a (2 ^ 256 * n256RInv),
    Nat.mul_mod b (2 ^ 256 * n256RInv), pow256_mul_n256RInv, Nat.mul_one, Nat.mod_mod] using h1

private theorem pow256_lt_2n256 : 2 ^ 256 < 2 * n256 := by decide
private theorem p256_lt_2n256 : p256 < 2 * n256 := by decide

private theorem list_take_drop_append {α : Type} {a b : List α} {k : Nat}
    (hk : k ≤ a.length) :
    (a.take k ++ b).take k = a.take k ∧ (a.take k ++ b).drop k = b := by
  have hl : (a.take k).length = k := List.length_take_of_le hk
  refine ⟨?_, ?_⟩
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hl,
      Nat.sub_self, List.drop_zero]

private theorem sep_rw {dm : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : dm =⋆ P) :
    dm =⋆ Q :=
  h ▸ hm

private theorem setFlag_mem {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop}
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    dm =⋆ WordsAt 0x0ffc#32 [flagW] ⋆
      (WordsAt 0x0d80#32 calStk ⋆ (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))))) := by
  unfold MainMem at hm
  exact sep_rw (by ac_rfl) hm

private theorem unSetFlag_mem {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop}
    (hm : dm =⋆ WordsAt 0x0ffc#32 [flagW] ⋆
      (WordsAt 0x0d80#32 calStk ⋆ (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))))))) :
    dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
  unfold MainMem
  exact sep_rw (by ac_rfl) hm

private theorem mainMem_slice_slot {dm : Mem 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {R : Mem 32 → Prop} {i : Nat} (hwsL : ws.length = 96) (hi : i < 12)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    dm =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * i)) (slotWords ws i) ⋆
      ((WordsAt 0x0df0#32 (ws.take (8 * i)) ⋆
        WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * (i + 1))) (ws.drop (8 * (i + 1)))) ⋆
        (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
  rw [mainMem_eq_tail, wordsAt_ws_slice hwsL hi] at hm
  exact sep_rw (by ac_rfl) hm

private theorem mainMem_rejoin_slot {dm : Mem 32}
    {calStk ws w u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {R : Mem 32 → Prop} {i : Nat} (hwsL : ws.length = 96) (hwL : w.length = 8) (hi : i < 12)
    (hm : dm =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * i)) w ⋆
      ((WordsAt 0x0df0#32 (ws.take (8 * i)) ⋆
        WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * (i + 1))) (ws.drop (8 * (i + 1)))) ⋆
        (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))) :
    dm =⋆ MainMem calStk (setSlotWords ws i w) u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
  rw [mainMem_eq_tail, ← wordsAt_ws_rejoin hwsL hwL hi]
  exact sep_rw (by ac_rfl) hm

private theorem mainMem_split_execOps {dm : Mem 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {R : Mem 32 → Prop} (hcalL : calStk.length = 28)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    dm =⋆ WordsAt (0x0df0#32 - 96#32) (calStk.drop 4) ⋆
      (WordsAt 0x0df0#32 ws ⋆
        (WordsAt 0x0d80#32 (calStk.take 4) ⋆
          MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
  rw [mainMem_eq_tail, calStk_split hcalL 24 (by decide)] at hm
  have h1 : (BitVec.ofNat 32 (4 * 24) : BitVec 32) = 96#32 := by decide
  rw [h1, show 28 - 24 = 4 by decide] at hm
  exact sep_rw (by ac_rfl) hm

private theorem mainMem_rejoin_execOps {dm : Mem 32}
    {calStk stk1 ws1 u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {R : Mem 32 → Prop} (hcalL : calStk.length = 28) (hstkL : stk1.length = 24)
    (hm : dm =⋆ WordsAt (0x0df0#32 - 96#32) stk1 ⋆
      (WordsAt 0x0df0#32 ws1 ⋆
        (WordsAt 0x0d80#32 (calStk.take 4) ⋆
          MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))) :
    dm =⋆ MainMem (calStk.take 4 ++ stk1) ws1 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
  have hL : (calStk.take 4 ++ stk1).length = 28 := by simp [hcalL, hstkL]
  have ⟨htk, hdr⟩ := list_take_drop_append (b := stk1) (by omega : 4 ≤ calStk.length)
  rw [mainMem_eq_tail, calStk_split hL 24 (by decide), show 28 - 24 = 4 by decide,
    show BitVec.ofNat 32 (4 * 24) = 96#32 by decide, htk, hdr]
  exact sep_rw (by ac_rfl) hm

private theorem toFp_r_mul_rinv_main : toFp (2 ^ 256) * toFp p256RInv = 1 := by
  apply Fin.ext
  change ((2 ^ 256 % p256) * (p256RInv % p256)) % p256 = 1 % p256
  rw [← Nat.mul_mod]
  exact p256R_mul_RInv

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
  valurun 0xaba, 2, 0xabe,
    [(0xaba, .ADDI .x10 .x2 (.int64 416)), (0xabc, .ADDI .x11 .x2 (.int64 384))]
  vjal 0xabe, 2, 0x854, .x1, -618
  have hmemX31 : d4.dmem =⋆ WordsAt (0x0df0#32 - 16#32) (cal4.drop 24) ⋆
      (WordsAt 0x0f90#32 x31Ws ⋆
        (WordsAt 0x0d80#32 (cal4.take 24) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
          (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0fb4#32 u2' ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
    have hm := hmem4M
    unfold MainMem at hm
    rw [calStk_split hcal4L 4 (by decide), show BitVec.ofNat 32 (4 * 4) = 16#32 by decide,
      show 28 - 4 = 24 by decide] at hm
    exact sep_rw (by ac_rfl) hm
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
    have ⟨htk, hdr⟩ := list_take_drop_append (b := stk5) (by omega : 24 ≤ cal4.length)
    unfold MainMem
    rw [calStk_split hcal5L 4 (by decide), show 28 - 4 = 24 by decide,
      show BitVec.ofNat 32 (4 * 4) = 16#32 by decide]
    dsimp only [cal5]
    rw [htk, hdr]
    exact sep_rw (by ac_rfl) hmem5
  -- 6. `make_x3(sp+484, sp+452)` (`0xac0..0xac4`): `x3_2` at `0x0fd4`
  valurun 0xac0, 2, 0xac4,
    [(0xac0, .ADDI .x10 .x2 (.int64 484)), (0xac2, .ADDI .x11 .x2 (.int64 452))]
  vjal 0xac4, 2, 0x854, .x1, -624
  have hmemX32 : d5.dmem =⋆ WordsAt (0x0df0#32 - 16#32) (cal5.drop 24) ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0d80#32 (cal5.take 24) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
          (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31' ⋆ (WordsAt 0x0fb4#32 u2' ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
    have hm := hmem5M
    unfold MainMem at hm
    rw [calStk_split hcal5L 4 (by decide), show BitVec.ofNat 32 (4 * 4) = 16#32 by decide,
      show 28 - 4 = 24 by decide] at hm
    exact sep_rw (by ac_rfl) hm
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
    have ⟨htk, hdr⟩ := list_take_drop_append (b := stk6) (by omega : 24 ≤ cal5.length)
    unfold MainMem
    rw [calStk_split hcal6L 4 (by decide), show 28 - 4 = 24 by decide,
      show BitVec.ofNat 32 (4 * 4) = 16#32 by decide]
    dsimp only [cal6]
    rw [htk, hdr]
    exact sep_rw (by ac_rfl) hmem6
  -- 7. `zero_w(sp, 24)` + `sw 256, 524(sp)` (`0xac6..0xad0`)
  valurun 0xac6, 2, 0xaca,
    [(0xac6, .ADD .x10 .x0 .x2), (0xac8, .ADDI .x11 .x0 (.int64 24))]
  vjal 0xaca, 2, 0x512, .x1, -1464
  have hmemZ24 : d6.dmem =⋆ WordsAt 0x0df0#32 (ws2.take 24) ⋆
      (WordsAt (0x0df0#32 + 96#32) (ws2.drop 24) ⋆
        (WordsAt 0x0d80#32 cal6 ⋆ MainTail u1' x31' u2' x32' startCyc flagW R)) := by
    have hm := hmem6M
    have hsp24 := WordsAt_append 0x0df0#32 (ws2.take 24) (ws2.drop 24) (by simp [hws2L])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 24 ≤ ws2.length),
      show BitVec.ofNat 32 (4 * 24) = 96#32 by decide] at hsp24
    rw [mainMem_eq_tail, hsp24] at hm
    exact sep_rw (by ac_rfl) hm
  refine eventually_verifyStep_join (zero_w_spec (n := 24) (retPc := 0xacc) (by decide)
    (by simp [hws2L]) (by decide) (by decide) (by decide) (by decide)
    (hFroSub _ 24 (by decide) (by decide)) (by vreg_norm) (by vreg_norm; exact hsp6)
    (by vreg_norm; decide) hmemZ24 hFro6 fun d7 hlp7 hmem7 hFro7 => ?_)
  have hsp7 : d7.regs.get .x2 = 0x0df0#32 := by
    rw [hlp7.1]
    vreg_norm
    exact hsp6
  let ws7 := List.replicate 24 0#32 ++ ws2.drop 24
  have hws7L : ws7.length = 96 := by simp [ws7, hws2L]
  have hmem7M : d7.dmem =⋆ MainMem cal6 ws7 u1' x31' u2' x32' startCyc flagW R := by
    have hre := WordsAt_append 0x0df0#32 (List.replicate 24 (0#32 : BitVec 32)) (ws2.drop 24)
      (by simp [hws2L])
    rw [List.length_replicate, show BitVec.ofNat 32 (4 * 24) = 96#32 by decide] at hre
    rw [mainMem_eq_tail]
    dsimp only [ws7]
    rw [hre]
    exact sep_rw (by ac_rfl) hmem7
  valu 0xacc, 4, .ADDI .x13 .x0 (.int64 256)
  refine verifyStep_sw_wordsAt (pc := 0xad0) (sz := 4) (rs2 := .x13) (rs1 := .x2) (off := 524)
    (base := 0x0ffc#32) (ws := [flagW]) (i := 0) (by decide) (setFlag_mem hmem7M)
    (by simp) (by simp) (by vreg_norm; rw [hsp7]; decide) (by decide) ?_
  intro dm8 hdm8 hmem8
  have hx13_8 : (execAluOp 0xacc d7.regs (.ADDI .x13 .x0 (.int64 256))).get .x13 = 256#32 := by
    vreg_norm
    decide
  rw [hx13_8] at hmem8
  have hFro8 : Fro dm8 := hdm8 ▸ framePreserved_idx_m (hFroSub 0x0ffc#32 1 (by decide) (by decide))
    (by decide) (by decide) hFro7
  have hws7_z2 : slotVal ws7 2 = 0 := by
    have h1 : slotWords ws7 2 = List.replicate 8 0#32 := by
      unfold slotWords ws7
      rw [List.drop_append_of_le_length (by decide), List.drop_replicate,
        List.take_append_of_le_length (by decide), List.take_replicate]
      rfl
    unfold slotVal
    rw [h1, evalWords32_replicate_zero]
  have hm0 : slotM ws7 2 = 0 := slotM_eq_zero_iff.mpr (by rw [hws7_z2]; rfl)
  have hOn7 : (jacPtOfSlots ws7).onCurve :=
    ⟨⟨(slotM ws7 0).isLt, (slotM ws7 1).isLt, (slotM ws7 2).isLt⟩,
      Or.inl (by simp [jacPtOfSlots, hm0])⟩
  have hInf7 : jacToAff (jacPtOfSlots ws7) = .inf := by
    unfold jacToAff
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
  -- 1. `beeu_inv_n(sp, sp+192)` (`0xa96..0xa9a`): `ws[0..31]` (slots 0..3), stk `[0x0dd0..0x0df0)`
  valurun 0xa96, 2, 0xa9a,
    [(0xa96, .ADD .x10 .x0 .x2), (0xa98, .ADDI .x11 .x2 (.int64 192))]
  vjal 0xa9a, 2, 0x6b0, .x1, -1002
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
    rw [mainMem_eq_tail, calStk_split hcalL 8 (by decide), hwsZ_sp,
      show BitVec.ofNat 32 (4 * 8) = 32#32 by decide, show 28 - 8 = 20 by decide] at hm
    exact sep_rw (by ac_rfl) hm
  have hsValZ : evalWords32 (slotWords wsZ 6) = s := by
    rw [hZ6]
    exact hS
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
    have ⟨htk, hdr⟩ := list_take_drop_append (b := stk1) (by omega : 20 ≤ calStk.length)
    have hws1Re : WordsAt 0x0df0#32 ws1 =
        WordsAt 0x0df0#32 wsLo1 ⋆ WordsAt (0x0df0#32 + 128#32) (wsZ.drop 32) := by
      have h := WordsAt_append 0x0df0#32 wsLo1 (wsZ.drop 32) (by simp [hwsLo1L, hwsZL])
      rwa [hwsLo1L, show BitVec.ofNat 32 (4 * 32) = 128#32 by decide] at h
    rw [mainMem_eq_tail, calStk_split hcal1L 8 (by decide), show 28 - 8 = 20 by decide,
      show BitVec.ofNat 32 (4 * 8) = 32#32 by decide, hws1Re]
    dsimp only [cal1]
    rw [htk, hdr]
    exact sep_rw (by ac_rfl) hmem1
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
    congr 2
    omega
  -- 2. `fe_mul_mod_n(sp+64, sp+64, const_R2_n)` (`0xa9c..0xaa8`): `s_inv_mont` in slot 2
  valurun 0xa9c, 2, 0xaa0,
    [(0xa9c, .ADDI .x10 .x2 (.int64 64)), (0xa9e, .ADD .x11 .x0 .x10)]
  vla 0xaa0, .x12, 0x0cc4#32, 0, 548
  vjal 0xaa8, 2, 0x760, .x1, -840
  have hmemMn1 : d1.dmem =⋆ WordsAt (0x0df0#32 - 64#32) (cal1.drop 12) ⋆
      (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (slotWords ws1 2) ⋆
        ((WordsAt 0x0df0#32 (ws1.take 16) ⋆
          WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 3)) (ws1.drop 24)) ⋆
          (WordsAt 0x0d80#32 (cal1.take 12) ⋆
            MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))) := by
    have hm := hmem1M
    rw [mainMem_eq_tail, calStk_split hcal1L 16 (by decide),
      wordsAt_ws_slice hws1L (by decide : 2 < 12),
      show BitVec.ofNat 32 (4 * 16) = 64#32 by decide, show 28 - 16 = 12 by decide] at hm
    exact sep_rw (by ac_rfl) hm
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
    have ⟨htk, hdr⟩ := list_take_drop_append (b := stk2) (by omega : 12 ≤ cal1.length)
    rw [mainMem_eq_tail, calStk_split hcal2L 16 (by decide), show 28 - 16 = 12 by decide,
      show BitVec.ofNat 32 (4 * 16) = 64#32 by decide]
    dsimp only [cal2, ws2]
    rw [htk, hdr, ← wordsAt_ws_rejoin hws1L hsInvML (by decide : 2 < 12)]
    exact sep_rw (by ac_rfl) hmem2
  have hsInvMEq : evalWords32 sInvM = (ordInvChain s * 2 ^ 256) % n256 := by
    rw [evalWords32_constR2n] at hsInvMCong
    have h1 : (evalWords32 sInvM * 2 ^ 256) % n256 =
        ((ordInvChain s * 2 ^ 256) * 2 ^ 256) % n256 := by
      unfold slotVal at hws1_s2
      rw [hsInvMCong, hws1_s2, Nat.mul_mod_mod, Nat.mul_assoc]
    have h2 := mod_n256_cancel_pow256 h1
    rwa [Nat.mod_eq_of_lt hsInvMLt] at h2
  have hws2_s2 : slotWords ws2 2 = sInvM := by
    dsimp only [ws2]
    rw [slotWords_setSlotWords hws1L hsInvML (by decide) (by decide), ite_eq_left rfl]
  have hws2_hi : ∀ j, 4 ≤ j → j < 12 → slotWords ws2 j = slotWords wsZ j := fun j hj1 hj2 => by
    dsimp only [ws2]
    rw [slotWords_setSlotWords hws1L hsInvML (by decide) hj2, ite_eq_right (by omega)]
    exact hws1_hi j hj1 hj2
  -- 3. `fe_mul_mod_n(sp+384, sp+256, sp+64)` (`0xaaa..0xab0`): `u1` at `0x0f70`
  valurun 0xaaa, 3, 0xab0,
    [(0xaaa, .ADDI .x10 .x2 (.int64 384)), (0xaac, .ADDI .x11 .x2 (.int64 256)),
      (0xaae, .ADDI .x12 .x2 (.int64 64))]
  vjal 0xab0, 2, 0x760, .x1, -848
  have hmemMn2 : d2.dmem =⋆ WordsAt (0x0df0#32 - 64#32) (cal2.drop 12) ⋆
      (WordsAt 0x0f70#32 u1Ws ⋆
        (WordsAt 0x0d80#32 (cal2.take 12) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
          (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
    have hm := hmem2M
    unfold MainMem at hm
    rw [calStk_split hcal2L 16 (by decide), show BitVec.ofNat 32 (4 * 16) = 64#32 by decide,
      show 28 - 16 = 12 by decide] at hm
    exact sep_rw (by ac_rfl) hm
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
    have ⟨htk, hdr⟩ := list_take_drop_append (b := stk3) (by omega : 12 ≤ cal2.length)
    unfold MainMem
    rw [calStk_split hcal3L 16 (by decide), show 28 - 16 = 12 by decide,
      show BitVec.ofNat 32 (4 * 16) = 64#32 by decide]
    dsimp only [cal3]
    rw [htk, hdr]
    exact sep_rw (by ac_rfl) hmem3
  have hu1'Eq : evalWords32 u1' = ordMul (z % n256) (ordInvChain s) := by
    have hz8 : evalWords32 (slotWords ws2 8) = z % n256 := by
      rw [hws2_hi 8 (by decide) (by decide)]
      exact hZ8
    rw [hz8, hsInvMEq, Nat.mul_mod_mod, ← Nat.mul_assoc] at hu1'Cong
    have h1 := mod_n256_cancel_pow256 hu1'Cong
    rwa [Nat.mod_eq_of_lt hu1'Lt] at h1
  -- 4. `fe_mul_mod_n(sp+452, sp+352, sp+64)` (`0xab2..0xab8`): `u2` at `0x0fb4`
  valurun 0xab2, 3, 0xab8,
    [(0xab2, .ADDI .x10 .x2 (.int64 452)), (0xab4, .ADDI .x11 .x2 (.int64 352)),
      (0xab6, .ADDI .x12 .x2 (.int64 64))]
  vjal 0xab8, 2, 0x760, .x1, -856
  have hmemMn3 : d3.dmem =⋆ WordsAt (0x0df0#32 - 64#32) (cal3.drop 12) ⋆
      (WordsAt 0x0fb4#32 u2Ws ⋆
        (WordsAt 0x0d80#32 (cal3.take 12) ⋆ (WordsAt 0x0df0#32 ws2 ⋆
          (WordsAt 0x0f70#32 u1' ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
            (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))) := by
    have hm := hmem3M
    unfold MainMem at hm
    rw [calStk_split hcal3L 16 (by decide), show BitVec.ofNat 32 (4 * 16) = 64#32 by decide,
      show 28 - 16 = 12 by decide] at hm
    exact sep_rw (by ac_rfl) hm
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
    have ⟨htk, hdr⟩ := list_take_drop_append (b := stk4) (by omega : 12 ≤ cal3.length)
    unfold MainMem
    rw [calStk_split hcal4L 16 (by decide), show 28 - 16 = 12 by decide,
      show BitVec.ofNat 32 (4 * 16) = 64#32 by decide]
    dsimp only [cal4]
    rw [htk, hdr]
    exact sep_rw (by ac_rfl) hmem4
  have hu2'Eq : evalWords32 u2' = ordMul r (ordInvChain s) := by
    have hr11 : evalWords32 (slotWords ws2 11) = r := by
      rw [hws2_hi 11 (by decide) (by decide), hZ11]
      exact hR
    rw [hr11, hsInvMEq, Nat.mul_mod_mod, ← Nat.mul_assoc] at hu2'Cong
    have h1 := mod_n256_cancel_pow256 hu2'Cong
    rwa [Nat.mod_eq_of_lt hu2'Lt] at h1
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
  have hZok := fun dZ wsZ hwsZL hZ6 hZ8 hZ9 hZ10 hZ11 hspZ hmemZ hFroZ =>
    main_scalars_zok_spec (dZ := dZ) (wsZ := wsZ) (flagW := flagW) hcalL hwsZL hu1L hx31L hu2L
      hx32L hs1 hsn hS hR hZ6 hZ8 hZ9 hZ10 hZ11 hF hspZ hmemZ hFroZ hcont
  -- Reduce `z` (slot 8) mod `n256` (`0xa7a..0xa94`)
  valu 0xa7a, 2, .ADDI .x10 .x2 (.int64 256)
  vla 0xa7c, .x11, 0x0c44#32, 0, 456
  vjal 0xa84, 2, 0x564, .x1, -1312
  refine eventually_verifyStep_join (lt8_spec (retPc := 0xa86)
    (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 8)) (b := 0x0c44#32)
    (xs := slotWords ws 8) (ys := constNWords) (slotWords_len hwsL (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by vreg_norm) (by vreg_norm; rw [hsp]; decide) (by vreg_norm)
    (mainMem_hasSlot hwsL hmem 8 (by decide)) (hasVerifyRodata_constN hro)
    fun d1 hd1m hlp1 ha0_1 => ?_)
  have hsp1 : d1.regs.get .x2 = 0x0df0#32 := by
    rw [hlp1.1]
    vreg_norm
    exact hsp
  vbne 0xa86, 2, 0xa96, .x10, .x0, 16
  rw [ha0_1, RegFile.get_x0, evalWords32_constN]
  by_cases hzLt : slotVal ws 8 < n256
  · rw [ite_eq_left (by exact hzLt : evalWords32 (slotWords ws 8) < n256),
      ite_eq_left (by decide : 1#32 ≠ 0#32)]
    exact hZok d1 ws hwsL rfl (by rw [hZ, Nat.mod_eq_of_lt (by omega)]) rfl rfl rfl hsp1
      (hd1m.symm ▸ hmem) (hd1m.symm ▸ ⟨hFd, hro⟩)
  · rw [ite_eq_right (by exact hzLt : ¬evalWords32 (slotWords ws 8) < n256),
      ite_eq_right (fun h => h rfl)]
    valurun 0xa88, 2, 0xa8c,
      [(0xa88, .ADDI .x10 .x2 (.int64 256)), (0xa8a, .ADD .x11 .x0 .x10)]
    vla 0xa8c, .x12, 0x0c44#32, 0, 440
    vjal 0xa94, 2, 0x5ac, .x1, -1256
    refine eventually_verifyStep_join (sub8_spec (retPc := 0xa96)
      (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 8)) (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 8))
      (b := 0x0c44#32) (xs := slotWords ws 8) (ys := constNWords)
      (slotWords_len hwsL (by decide)) (slotWords_len hwsL (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl rfl) (Or.inr (Or.inr (by decide)))
      (framePreserved_main_sub hFroAll (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; rw [hsp1]; decide) (by vreg_norm; rw [hsp1]; decide)
      (by vreg_norm) (mainMem_slice_slot hwsL (by decide) (hd1m.symm ▸ hmem))
      (hd1m.symm ▸ ⟨hFd, hro⟩)
      (hd1m.symm ▸ mainMem_hasSlot hwsL hmem 8 (by decide))
      (hasVerifyRodata_constN (hd1m.symm ▸ hro))
      fun d2 zOut bout hzOutL hbout hsubEq hlp2 _ hmem2 hFro2 => ?_)
    let wsZ := setSlotWords ws 8 zOut
    have hwsZL : wsZ.length = 96 := setSlotWords_len hwsL hzOutL (by decide)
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
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hKeep : ∀ j, j < 12 → j ≠ 8 → slotWords wsZ j = slotWords ws j := fun j hj hne => by
      dsimp only [wsZ]
      rw [slotWords_setSlotWords hwsL hzOutL (by decide) hj, ite_eq_right hne]
    exact hZok d2 wsZ hwsZL (hKeep 6 (by decide) (by decide)) hzMod
      (hKeep 9 (by decide) (by decide)) (hKeep 10 (by decide) (by decide))
      (hKeep 11 (by decide) (by decide))
      (by rw [hlp2.1]; vreg_norm; exact hsp1)
      (mainMem_rejoin_slot hwsL hzOutL (by decide) hmem2) hFro2

/-! ## 3. Phase 3 (`0xad4..0xb26`): 257-Step Shamir's Trick Loop -/

private theorem nafBit_mem (u i : Nat) :
    joyeYenNafBit u i = -1 ∨ joyeYenNafBit u i = 0 ∨ joyeYenNafBit u i = 1 := by
  unfold joyeYenNafBit
  have h1 : (u + u / 2) / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 : u / 2 ^ (i + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  split <;> omega

private theorem bv32_ofNat_slt_zero_false {m : Nat} (hm : m < 256) :
    (BitVec.ofNat 32 m).slt 0#32 = false := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 32), ite_eq_left (by omega : 2 * m < 2 ^ 32)]
  exact decide_eq_false (by change ¬((m : Int) < 0); omega)

private theorem bv32_zero_sub1_slt_zero :
    (BitVec.ofNat 32 0 + (-1 : Int64).toBitVec.setWidth 32).slt 0#32 = true := by decide

/-- Phase 3 of `main` (`0xad4..0xb26`): runs `k` iterations (`i = k-1 .. 0`) of Shamir's trick,
matching `shamirAffLoop u1 u2 G_aff (.pt qx qy) k` identically. -/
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
          valu 0xb1c, 2, .ADDI .x13 .x13 (.int64 (-1))
          let jNext := BitVec.ofNat 32 j + (-1 : Int64).toBitVec.setWidth 32
          refine verifyStep_sw_wordsAt (pc := 0xb1e) (sz := 4) (rs2 := .x13) (rs1 := .x2)
            (off := 524) (base := 0x0ffc#32) (ws := [BitVec.ofNat 32 j]) (i := 0) (by decide)
            (setFlag_mem hmem3) (by simp only [List.length_singleton]; decide) (by simp)
            (by vreg_norm; rw [hsp3]; decide) (by decide) ?_
          intro dm4 hdm4 hmem4
          have hx13_4 : (execAluOp 0xb1c (d3.regs.set .x13 (BitVec.ofNat 32 j))
              (.ADDI .x13 .x13 (.int64 (-1)))).get .x13 = jNext := by
            vreg_norm
            rfl
          rw [hx13_4] at hmem4
          have hFro4 : F dm4 ∧ HasVerifyRodata dm4 := hdm4 ▸ framePreserved_idx_m
            (framePreserved_main_sub (base := 0x0ffc#32) (n := 1) hFroAll (by decide) (by decide))
            (by decide) (by decide) ⟨hF3, hro3⟩
          vbge 0xb22, 4, 0xad4, .x13, .x0, -78
          vreg_norm
          cases j with
          | zero =>
            rw [bv32_zero_sub1_slt_zero, Bool.not_true, ite_eq_right (by decide)]
            have hAff0 : jacToAff (jacPtOfSlots ws3) =
                shamirAffLoop (evalWords32 u1Ws) (evalWords32 u2Ws) G_aff (.pt qx qy) 1
                  (jacToAff (jacPtOfSlots ws)) := by
              unfold shamirAffLoop
              exact hAff3
            rw [List.set_cons_zero] at hmem4
            exact hcont _ cal3 ws3 jNext hcal3L hws3L hOn3 hCl3 hAff0 h11_3
              (by vreg_norm; exact hsp3) (unSetFlag_mem hmem4) hFro4.2 hFro4.1
          | succ m =>
            have hjn := bv32_sub_1_nat m
            have hslt := bv32_ofNat_slt_zero_false (m := m) (by omega)
            rw [hjn, hslt, Bool.not_false, ite_eq_left rfl]
            have hmem4M : dm4 =⋆ MainMem cal3 ws3 u1Ws x31Ws u2Ws x32Ws startCyc
                (BitVec.ofNat 32 (m + 1 - 1)) R := by
              rw [show m + 1 - 1 = m by omega]
              dsimp only [jNext] at hmem4
              rw [hjn, List.set_cons_zero] at hmem4
              exact unSetFlag_mem hmem4
            refine ih _ cal3 ws3 (by omega) (by omega) hcal3L hws3L hOn3 hCl3
              (by unfold slotM slotVal; rw [h9_3]; exact hQx)
              (by unfold slotM slotVal; rw [h10_3]; exact hQy)
              (by vreg_norm; exact hsp3) hmem4M hFro4.2 hFro4.1
              fun d' cal' ws' flag' hcal'L hws'L hOn' hCl' hAff' h11' hsp' hmem' hro' hF' => ?_
            exact hcont d' cal' ws' flag' hcal'L hws'L hOn' hCl'
              (by unfold shamirAffLoop; rw [← hAff3]; exact hAff') (h11'.trans h11_3) hsp' hmem'
              hro' hF'
        -- Execute `get_naf_bit` for `u2` (`0xb02..0xb16`)
        valurun 0xb02, 2, 0xb06,
          [(0xb02, .ADDI .x10 .x2 (.int64 484)), (0xb04, .ADDI .x11 .x2 (.int64 452))]
        refine verifyStep_lw (pc := 0xb06) (sz := 4) (rd := .x12) (rs1 := .x2) (off := 524)
          (v := BitVec.ofNat 32 j) (by decide)
          (by vreg_norm
              rw [hsp2, show (0x0df0#32 : BitVec 32) +
                (524 : Int64).toBitVec.setWidth 32 = 0x0ffc#32 by decide]
              exact mainMem_hasFlag hmem2)
          (by vreg_norm; rw [hsp2]; decide) ?_
        vjal 0xb0a, 2, 0x878, .x1, -658
        refine eventually_verifyStep_join (get_naf_bit_spec (retPc := 0xb0c) (i := j)
          (x3Ptr := 0x0fd4#32) (uPtr := 0x0fb4#32) (x3Ws := x32Ws) (uWs := u2Ws)
          hx32L hu2L (by omega) hx32Eq (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by vreg_norm) (by vreg_norm; rw [hsp2]; decide)
          (by vreg_norm; rw [hsp2]; decide) (by vreg_norm)
          (mainMem_hasX32 hx32L hmem2) (mainMem_hasU2 hu2L hmem2)
          fun d2b hd2bm hsp2b ha0_2b => ?_)
        have hsp2b' : d2b.regs.get .x2 = 0x0df0#32 := by
          rw [hsp2b]
          vreg_norm
          exact hsp2
        vbeq 0xb0c, 2, 0xb18, .x10, .x0, 12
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
          valurun 0xb0e, 3, 0xb16,
            [(0xb0e, .SLT .x12 .x10 .x0), (0xb12, .ADDI .x11 .x2 (.int64 288)),
              (0xb14, .ADD .x10 .x0 .x2)]
          vjal 0xb16, 2, 0x940, .x1, -470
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
                simp [slotWords]
                congr 1
                omega
            rwa [heq, show 4 * 72 = 32 * 9 by decide] at h1
          have hQx2 : toFp (evalWords32 (slotWords ws2 9)) * toFp p256RInv = toFp qx := by
            change slotM ws2 9 = toFp qx
            unfold slotM slotVal
            rw [h9_2]
            exact hQx
          have hQy2 : toFp (evalWords32 (slotWords ws2 10)) * toFp p256RInv = toFp qy := by
            change slotM ws2 10 = toFp qy
            unfold slotM slotVal
            rw [h10_2]
            exact hQy
          refine eventually_verifyStep_join (point_add_aff_ws_spec (retPc := 0xb18)
            (sp := 0x0df0#32)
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
            unfold shamirAffStep
            dsimp only
            rw [← hAff1, ← hAff2, ite_eq_right hd2z, hAff3]
            by_cases hlt : joyeYenNafBit (evalWords32 u2Ws) j < 0
            · rw [ite_eq_left (hnf2.mpr hlt), ite_eq_left hlt]
            · rw [ite_eq_right (fun h => hlt (hnf2.mp h)), ite_eq_right hlt]
          exact hAfterU2 d3 cal3 ws3 hcal3L hws3L hOn3 hCl3 hStepEq (hs9.trans h9_2)
            (hs10.trans h10_2) (hs11.trans h11_2) hsp3 hmem3 hro3 hF3
      -- Execute `get_naf_bit` for `u1` (`0xae6..0xb00`)
      valurun 0xae6, 2, 0xaea,
        [(0xae6, .ADDI .x10 .x2 (.int64 416)), (0xae8, .ADDI .x11 .x2 (.int64 384))]
      refine verifyStep_lw (pc := 0xaea) (sz := 4) (rd := .x12) (rs1 := .x2) (off := 524)
        (v := BitVec.ofNat 32 j) (by decide)
        (by vreg_norm
            rw [hsp1, show (0x0df0#32 : BitVec 32) +
              (524 : Int64).toBitVec.setWidth 32 = 0x0ffc#32 by decide]
            exact mainMem_hasFlag hmem1)
        (by vreg_norm; rw [hsp1]; decide) ?_
      vjal 0xaee, 2, 0x878, .x1, -630
      refine eventually_verifyStep_join (get_naf_bit_spec (retPc := 0xaf0) (i := j)
        (x3Ptr := 0x0f90#32) (uPtr := 0x0f70#32) (x3Ws := x31Ws) (uWs := u1Ws)
        hx31L hu1L (by omega) hx31Eq (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by vreg_norm) (by vreg_norm; rw [hsp1]; decide)
        (by vreg_norm; rw [hsp1]; decide) (by vreg_norm)
        (mainMem_hasX31 hx31L hmem1) (mainMem_hasU1 hu1L hmem1)
        fun d1b hd1bm hsp1b ha0_1b => ?_)
      have hsp1b' : d1b.regs.get .x2 = 0x0df0#32 := by
        rw [hsp1b]
        vreg_norm
        exact hsp1
      vbeq 0xaf0, 2, 0xb02, .x10, .x0, 18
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
        valu 0xaf2, 4, .SLT .x12 .x10 .x0
        vla 0xaf6, .x11, 0x0ce4#32, 0, 494
        valu 0xafe, 2, .ADD .x10 .x0 .x2
        vjal 0xb00, 2, 0x940, .x1, -448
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
          · rw [ite_eq_left (hnf1.mpr hlt), ite_eq_left hlt]
            rfl
          · rw [ite_eq_right (fun h => hlt (hnf1.mp h)), ite_eq_right hlt]
            rfl
        exact hAfterU1 d2 cal2 ws2 hcal2L hws2L hOn2 hCl2 hU1Eq (hs9.trans h9_1)
          (hs10.trans h10_1) (hs11.trans h11_1) hsp2 hmem2 hro2 hF2
    -- Execute Step A: check `is_zero8(sp+64)` and conditionally run `prog_dbl` (`0xad4..0xae4`)
    valu 0xad4, 2, .ADDI .x10 .x2 (.int64 64)
    vjal 0xad6, 2, 0x51e, .x1, -1464
    refine eventually_verifyStep_join (is_zero8_spec (retPc := 0xad8)
      (base := 0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (xs := slotWords ws 2)
      (slotWords_len hwsL (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by vreg_norm) (by vreg_norm; rw [hsp]; decide) (mainMem_hasSlot hwsL hmem 2 (by decide))
      fun d0 hd0m hlp0 ha0_0 => ?_)
    have hsp0 : d0.regs.get .x2 = 0x0df0#32 := by
      rw [hlp0.1]
      vreg_norm
      exact hsp
    vbne 0xad8, 2, 0xae6, .x10, .x0, 14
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
      vla 0xada, .x10, 0x0bb0#32, 0, 214
      valu 0xae2, 2, .ADD .x11 .x0 .x2
      vjal 0xae4, 2, 0x8d4, .x1, -528
      refine eventually_verifyStep_join (exec_ops_spec (retPc := 0xae6) (hs := progDblHalfs)
        (fr := fun _ => false) progDbl_valid (by simp [hcalL]) hwsL (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (framePreserved_main_sub hF (by decide) (by decide))
        (framePreserved_main_sub hF (by decide) (by decide)) (fun _ hf => by cases hf)
        (by vreg_norm) (by vreg_norm; exact hsp0) (by vreg_norm) (by vreg_norm; exact hsp0)
        (mainMem_split_execOps hcalL (hd0m.symm ▸ hmem))
        (hasVerifyRodata_progDbl (hd0m.symm ▸ hro)) (hd0m.symm ▸ hro) (hd0m.symm ▸ hFd)
        fun d1 stk1 ws1 hstk1L hws1L hM1 _ hTouch1 hsp1 hmem1 hro1 hF1 => ?_)
      have ⟨hD0, hD1, hD2⟩ := progDbl_jacDouble (fun t => slotM ws t.val)
      have ⟨hOn1, hCl1, hAff1⟩ := jacPtOfSlots_onCurve_double hOn hZneM
        ((hM1 0).trans hD0) ((hM1 1).trans hD1) ((hM1 2).trans hD2)
      exact hAfterDbl d1 (calStk.take 4 ++ stk1) ws1 (by simp [hcalL, hstk1L]) hws1L hOn1 hCl1
        hAff1 (hTouch1 9 progDbl_untouched.2.2.1) (hTouch1 10 progDbl_untouched.2.2.2.1)
        (hTouch1 11 progDbl_untouched.2.2.2.2) hsp1 (mainMem_rejoin_execOps hcalL hstk1L hmem1)
        hro1 hF1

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
  vla 0xb4c, .x10, 0x0c04#32, 0, 184
  valu 0xb54, 2, .ADD .x11 .x0 .x2
  vjal 0xb56, 2, 0x8d4, .x1, -642
  refine eventually_verifyStep_join (exec_ops_spec (retPc := 0xb58) (hs := progCmpxHalfs)
    (fr := fun _ => false) progCmpx_valid (by simp [hcalCL]) hwsCL (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (framePreserved_main_sub hF (by decide) (by decide))
    (framePreserved_main_sub hF (by decide) (by decide)) (fun _ hf => by cases hf)
    (by vreg_norm) (by vreg_norm; exact hspC) (by vreg_norm) (by vreg_norm; exact hspC)
    (mainMem_split_execOps hcalCL hmC) (hasVerifyRodata_progCmpx hroC) hroC hFC
    fun dA stkA wsA hstkAL hwsAL hMA hFrA hTouchA hspA hmemA hroA hFA => ?_)
  let calA := calC.take 4 ++ stkA
  have hcalAL : calA.length = 28 := by simp [calA, hcalCL, hstkAL]
  have hmemAM := mainMem_rejoin_execOps hcalCL hstkAL hmemA
  valurun 0xb58, 2, 0xb5c,
    [(0xb58, .ADDI .x10 .x2 (.int64 224)), (0xb5a, .ADD .x11 .x0 .x2)]
  vjal 0xb5c, 2, 0x54a, .x1, -1554
  refine eventually_verifyStep_join (eq8_spec (retPc := 0xb5e)
    (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 7)) (b := 0x0df0#32)
    (xs := slotWords wsA 7) (ys := slotWords wsA 0)
    (slotWords_len hwsAL (by decide)) (slotWords_len hwsAL (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by vreg_norm) (by vreg_norm; rw [hspA]; decide) (by vreg_norm; exact hspA)
    (mainMem_hasSlot hwsAL hmemAM 7 (by decide))
    (by simpa using mainMem_hasSlot hwsAL hmemAM 0 (by decide))
    fun dB hdBm hlpB ha0_B => ?_)
  have hspB : dB.regs.get .x2 = 0x0df0#32 := by
    rw [hlpB.1]
    vreg_norm
    exact hspA
  vbne 0xb5e, 2, 0xb8c, .x10, .x0, 46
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
        unfold slotM slotVal
        rw [h4C, evalWords32_constR2p]
        have h1 : toFp ((2 ^ 256 * 2 ^ 256) % p256) = toFp (2 ^ 256) * toFp (2 ^ 256) := by
          apply Fin.ext
          change ((2 ^ 256 * 2 ^ 256) % p256) % p256 = _
          rw [Nat.mod_mod, Nat.mul_mod]
          rfl
        rw [h1, Fin.mul_assoc, toFp_r_mul_rinv_main, Fin.mul_one]
      have h11M : slotM wsC 11 * slotM wsC 4 = toFp (slotVal wsC 11) := by
        rw [h4M]
        unfold slotM
        rw [Fin.mul_assoc, Fin.mul_comm (toFp p256RInv), toFp_r_mul_rinv_main, Fin.mul_one]
      rw [hm7, h11M, hM2C]
      grobner
    have h0M : slotM wsA 0 = toFp rx * slotM ws 2 ^ 2 := by
      rw [hrxMulZ2]
      unfold slotM slotVal at hM0C ⊢
      rw [hA0]
      exact hM0C
    have hZ2ne : slotM ws 2 ^ 2 ≠ 0 := by
      intro h0
      have hZne : slotM ws 2 ≠ 0 := fun hz => hZ0 (slotM_eq_zero_iff.mp hz)
      have h1 : slotM ws 2 * slotM ws 2 = 0 := by grobner
      exact hZne (fp_mul_cancel hZne (by rw [Fin.mul_zero]; exact h1))
    constructor
    · intro heq
      have hmEq : slotM wsA 7 = slotM wsA 0 := by unfold slotM slotVal; rw [heq]
      rw [h7M, h0M, Fin.mul_comm (toFp (slotVal wsC 11)), Fin.mul_comm (toFp rx)] at hmEq
      have hv := congrArg Fin.val (fp_mul_cancel hZ2ne hmEq.symm)
      rwa [toFp_val_of_lt hrxLt, toFp_val_of_lt hrtryLt] at hv
    · intro hrxEq
      have hmEq : slotM wsA 7 = slotM wsA 0 := by rw [h7M, h0M, hrxEq]
      unfold slotM at hmEq
      rw [Fin.mul_comm (toFp (slotVal wsA 7)), Fin.mul_comm (toFp (slotVal wsA 0))] at hmEq
      have hv := congrArg Fin.val (fp_mul_cancel toFp_p256RInv_ne_zero hmEq)
      rwa [toFp_val_of_lt hfr7, toFp_val_of_lt hfr0A] at hv
  by_cases heq70 : evalWords32 (slotWords wsA 7) = evalWords32 (slotWords wsA 0)
  · rw [ite_eq_left heq70, ite_eq_left (by decide : 1#32 ≠ 0#32)]
    valu 0xb8c, 2, .ADDI .x10 .x0 (.int64 1)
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
    fun _ _ h1 h2 => framePreserved_main_sub hFroAll h1 h2
  -- Freeze `Z` (`0xb26..0xb2a`)
  valurun 0xb26, 2, 0xb2a,
    [(0xb26, .ADDI .x10 .x2 (.int64 64)), (0xb28, .ADD .x11 .x0 .x10)]
  vjal 0xb2a, 2, 0x656, .x1, -1236
  refine eventually_verifyStep_join (fe_freeze_spec (retPc := 0xb2c)
    (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (slotWords_len hwsL (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (framePreserved_main_sub hF (by decide) (by decide)) (by vreg_norm)
    (by vreg_norm; rw [hsp]; decide) (mainMem_slice_slot hwsL (by decide) hmem) hro hFd
    fun d1 zFr hzFrL hzFrEq hsp1 _ hmem1 hro1 hF1 => ?_)
  have hsp1' : d1.regs.get .x2 = 0x0df0#32 := by
    rw [hsp1]
    vreg_norm
    exact hsp
  let ws1 := setSlotWords ws 2 zFr
  have hws1L : ws1.length = 96 := setSlotWords_len hwsL hzFrL (by decide)
  have hmem1M := mainMem_rejoin_slot hwsL hzFrL (by decide : 2 < 12) hmem1
  have hws1_s2 : slotVal ws1 2 = slotVal ws 2 % p256 := by
    unfold slotVal ws1
    rw [slotWords_setSlotWords hwsL hzFrL (by decide) (by decide), ite_eq_left rfl]
    exact hzFrEq
  have hws1_M2 : slotM ws1 2 = slotM ws 2 := by
    unfold slotM
    rw [hws1_s2, show toFp (slotVal ws 2 % p256) = toFp (slotVal ws 2) from
      Fin.ext (Nat.mod_mod _ _)]
  -- Check `is_zero8(sp+64)` (`0xb2c..0xb30`)
  valu 0xb2c, 2, .ADDI .x10 .x2 (.int64 64)
  vjal 0xb2e, 2, 0x51e, .x1, -1552
  refine eventually_verifyStep_join (is_zero8_spec (retPc := 0xb30)
    (base := 0x0df0#32 + BitVec.ofNat 32 (32 * 2)) (xs := slotWords ws1 2)
    (slotWords_len hws1L (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by vreg_norm) (by vreg_norm; rw [hsp1']; decide) (mainMem_hasSlot hws1L hmem1M 2 (by decide))
    fun d2 hd2m hlp2 ha0_2 => ?_)
  have hsp2 : d2.regs.get .x2 = 0x0df0#32 := by
    rw [hlp2.1]
    vreg_norm
    exact hsp1'
  vbne 0xb30, 2, 0xb88, .x10, .x0, 88
  rw [ha0_2, RegFile.get_x0]
  by_cases hZ0 : slotVal ws 2 % p256 = 0
  · have hZ10 : evalWords32 (slotWords ws1 2) = 0 := by
      change slotVal ws1 2 = 0
      rw [hws1_s2]
      exact hZ0
    rw [ite_eq_left hZ10, ite_eq_left (by decide : 1#32 ≠ 0#32)]
    have hInf : jacToAff (jacPtOfSlots ws) = .inf := by
      unfold jacToAff
      have hm0 : slotM ws 2 = 0 := slotM_eq_zero_iff.mpr hZ0
      simp [jacPtOfSlots, hm0]
    exact ret_invalid_step (hpost _ calStk ws1 flagW hcalL hws1L (by vreg_norm; exact hsp2)
      (by vreg_norm; rw [hInf]) (hd2m.symm ▸ hmem1M) (hd2m.symm ▸ hro1) (hd2m.symm ▸ hF1))
  · have hZ1ne : evalWords32 (slotWords ws1 2) ≠ 0 := by
      change slotVal ws1 2 ≠ 0
      rw [hws1_s2]
      exact hZ0
    rw [ite_eq_right hZ1ne, ite_eq_right (fun h => h rfl)]
    have hPzNe : (jacPtOfSlots ws).Z % p256 ≠ 0 := by
      intro hz0
      have hm0 : slotM ws 2 = 0 := by
        simpa [jacPtOfSlots, toFp_val_self] using toFp_eq_zero_iff.mpr hz0
      exact hZ0 (slotM_eq_zero_iff.mp hm0)
    let rx := fpMul (jacPtOfSlots ws).X (fpSqr (fpInv (jacPtOfSlots ws).Z))
    let ry := fpMul (jacPtOfSlots ws).Y
      (fpMul (fpSqr (fpInv (jacPtOfSlots ws).Z)) (fpInv (jacPtOfSlots ws).Z))
    have hAffEq : jacToAff (jacPtOfSlots ws) = .pt rx ry := jacToAff_eq_pair hPzNe
    have hrxLt : rx < p256 := Nat.mod_lt _ (by decide)
    have hrxMulZ2 : toFp rx * slotM ws 2 ^ 2 = slotM ws 0 := by
      have hzi : toFp (fpInv (jacPtOfSlots ws).Z) * slotM ws 2 = 1 := by
        have h1 := congrArg toFp (fpInv_mul_eq_one (a := (jacPtOfSlots ws).Z) hPzNe)
        have h2 : toFp (jacPtOfSlots ws).Z = slotM ws 2 := toFp_val_self (slotM ws 2)
        rw [toFp_mul, h2] at h1
        simpa [show toFp 1 = 1 by decide] using h1
      dsimp only [rx]
      simp only [toFp_mul, toFp_sqr]
      have hx0 : toFp (jacPtOfSlots ws).X = slotM ws 0 := toFp_val_self (slotM ws 0)
      rw [hx0]
      grobner
    -- Freeze `X` (slot 0) (`0xb32..0xb36`)
    valurun 0xb32, 2, 0xb36,
      [(0xb32, .ADD .x10 .x0 .x2), (0xb34, .ADD .x11 .x0 .x2)]
    vjal 0xb36, 2, 0x656, .x1, -1248
    have hmemS0 : d2.dmem =⋆ WordsAt 0x0df0#32 (slotWords ws1 0) ⋆
        ((WordsAt 0x0df0#32 (ws1.take 0) ⋆
          WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 1)) (ws1.drop 8)) ⋆
          (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
      simpa using mainMem_slice_slot (i := 0) hws1L (by decide) (hd2m.symm ▸ hmem1M)
    refine eventually_verifyStep_join (fe_freeze_spec (retPc := 0xb38) (dst := 0x0df0#32)
      (slotWords_len hws1L (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (framePreserved_main_sub hF (by decide) (by decide)) (by vreg_norm) (by vreg_norm; exact hsp2)
      hmemS0
      (hd2m.symm ▸ hro1) (hd2m.symm ▸ hF1)
      fun d3 xFr hxFrL hxFrEq hsp3 _ hmem3 hro3 hF3 => ?_)
    have hsp3' : d3.regs.get .x2 = 0x0df0#32 := by
      rw [hsp3]
      vreg_norm
      exact hsp2
    let ws3 := setSlotWords ws1 0 xFr
    have hws3L : ws3.length = 96 := setSlotWords_len hws1L hxFrL (by decide)
    have hmem3M : d3.dmem =⋆ MainMem calStk ws3 u1Ws x31Ws u2Ws x32Ws startCyc flagW R :=
      mainMem_rejoin_slot hws1L hxFrL (by decide : 0 < 12) (by simpa using hmem3)
    -- Copy `const_R2_p` into slot 4 (`0xb38..0xb44`) and set `524(sp) ← 1` (`0xb46..0xb48`)
    valu 0xb38, 2, .ADDI .x10 .x2 (.int64 128)
    vla 0xb3a, .x11, 0x0c64#32, 0, 298
    valu 0xb42, 2, .ADDI .x12 .x0 (.int64 8)
    vjal 0xb44, 2, 0x504, .x1, -1600
    refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0xb46)
      (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 4)) (src := 0x0c64#32)
      (srcWs := constR2pWords) (by decide) (slotWords_len hws3L (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr (Or.inr (by decide))) (hFroSub _ 8 (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; rw [hsp3']; decide) (by vreg_norm)
      (by vreg_norm; exact bv32_pos8) (mainMem_slice_slot hws3L (by decide) hmem3M)
      (hasVerifyRodata_constR2p hro3) ⟨hF3, hro3⟩
      fun d4 hlp4 hmem4 hFro4 => ?_)
    have hsp4 : d4.regs.get .x2 = 0x0df0#32 := by
      rw [hlp4.1]
      vreg_norm
      exact hsp3'
    let ws4 := setSlotWords ws3 4 constR2pWords
    have hws4L : ws4.length = 96 := setSlotWords_len hws3L (by decide) (by decide)
    have hmem4M := mainMem_rejoin_slot hws3L (by decide) (by decide : 4 < 12) hmem4
    valu 0xb46, 2, .ADDI .x13 .x0 (.int64 1)
    refine verifyStep_sw_wordsAt (pc := 0xb48) (sz := 4) (rs2 := .x13) (rs1 := .x2) (off := 524)
      (base := 0x0ffc#32) (ws := [flagW]) (i := 0) (by decide) (setFlag_mem hmem4M)
      (by simp) (by simp) (by vreg_norm; rw [hsp4]; decide) (by decide) ?_
    intro dm5 hdm5 hmem5
    have hx13_5 : (execAluOp 0xb46 d4.regs (.ADDI .x13 .x0 (.int64 1))).get .x13 = 1#32 := by
      vreg_norm
      exact bv32_pos1
    rw [hx13_5] at hmem5
    have hFro5 := hdm5 ▸ framePreserved_idx_m (hFroSub 0x0ffc#32 1 (by decide) (by decide))
      (by decide) (by decide) hFro4
    have hCmpxOne := fun dC calC wsC flC hcalCL hwsCL hfr0C hM0C hM2C h4C hrtryLt hspC hmC
        hroC hFC hOkImp hNoCont =>
      main_cmpx_attempt_spec (dC := dC) (calC := calC) (wsC := wsC) (flC := flC) hcalCL hwsCL hZ0
        hrxLt hAffEq hrxMulZ2 hfr0C hM0C hM2C h4C hrtryLt hF hspC hmC hroC hFC hOkImp hpost hNoCont
    -- Initial workspace invariants at `0xb4c` (try 1: `r_try = r`)
    have hws4_0 : slotVal ws4 0 = slotVal ws 0 % p256 := by
      unfold slotVal ws4 ws3
      rw [slotWords_setSlotWords hws3L (by decide) (by decide) (by decide),
        ite_eq_right (by decide),
        slotWords_setSlotWords hws1L hxFrL (by decide) (by decide), ite_eq_left rfl, hxFrEq]
      unfold ws1
      rw [slotWords_setSlotWords hwsL hzFrL (by decide) (by decide), ite_eq_right (by decide)]
    have hws4_0L : slotVal ws4 0 < p256 := by
      rw [hws4_0]
      exact Nat.mod_lt _ (by decide)
    have hws4_M0 : slotM ws4 0 = slotM ws 0 := by
      unfold slotM
      rw [hws4_0, show toFp (slotVal ws 0 % p256) = toFp (slotVal ws 0) from
        Fin.ext (Nat.mod_mod _ _)]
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
    vbeq 0xb64, 2, 0xb88, .x13, .x0, 36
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
    valurun 0xb6a, 2, 0xb6e,
      [(0xb6a, .ADDI .x10 .x2 (.int64 352)), (0xb6c, .ADD .x11 .x0 .x10)]
    vla 0xb6e, .x12, 0x0c44#32, 0, 214
    vjal 0xb76, 2, 0x586, .x1, -1520
    refine eventually_verifyStep_join (add8_spec (retPc := 0xb78)
      (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 11))
      (b := 0x0c44#32) (xs := slotWords ws5 11) (ys := constNWords)
      (slotWords_len hws5L (by decide)) (slotWords_len hws5L (by decide)) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inl rfl) (Or.inr (Or.inr (by decide))) (hFroSub _ 8 (by decide) (by decide))
      (by vreg_norm) (by vreg_norm; rw [hsp5]; decide) (by vreg_norm; rw [hsp5]; decide)
      (by vreg_norm) (mainMem_slice_slot hws5L (by decide) hmem6M) hFro6
      (mainMem_hasSlot hws5L hmem6M 11 (by decide)) (hasVerifyRodata_constN hFro6.2)
      fun d7 rnOut cOut hrnOutL hcOut haddEq hlp7 ha0_7 hmem7 hFro7 => ?_)
    have hsp7 : d7.regs.get .x2 = 0x0df0#32 := by
      rw [hlp7.1]
      vreg_norm
      exact hsp5
    let ws7 := setSlotWords ws5 11 rnOut
    have hws7L : ws7.length = 96 := setSlotWords_len hws5L hrnOutL (by decide)
    have hmem7M := mainMem_rejoin_slot hws5L hrnOutL (by decide : 11 < 12) hmem7
    rw [evalWords32_constN, show evalWords32 (slotWords ws5 11) = r by
      change slotVal ws5 11 = r
      unfold slotVal
      rw [h5_11]
      exact hws4_11] at haddEq
    have hrxModIff : rx % n256 = r ↔ rx = r + n256 := by
      have h2n := p256_lt_2n256
      have hrxNeR' : rx ≠ r := by rwa [hws4_11] at hrxNeR
      by_cases hltN : rx < n256
      · rw [Nat.mod_eq_of_lt hltN]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    vbne 0xb78, 2, 0xb88, .x10, .x0, 16
    rw [ha0_7, RegFile.get_x0]
    by_cases hc0 : cOut = 0#32
    · rw [ite_eq_right (fun h => h hc0)]
      have hc0N : cOut.toNat = 0 := by rw [hc0]; rfl
      rw [hc0N, Nat.zero_mul, Nat.add_zero] at haddEq
      -- Check `r + n256 < p256` (`0xb7a..0xb86`)
      valu 0xb7a, 2, .ADDI .x10 .x2 (.int64 352)
      vla 0xb7c, .x11, 0x0c24#32, 0, 168
      vjal 0xb84, 2, 0x564, .x1, -1568
      refine eventually_verifyStep_join (lt8_spec (retPc := 0xb86)
        (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (b := 0x0c24#32)
        (xs := slotWords ws7 11) (ys := constPWords) (slotWords_len hws7L (by decide)) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by vreg_norm) (by vreg_norm; rw [hsp7]; decide) (by vreg_norm)
        (mainMem_hasSlot hws7L hmem7M 11 (by decide)) (hasVerifyRodata_constP hFro7.2)
        fun d8 hd8m hlp8 ha0_8 => ?_)
      have hsp8 : d8.regs.get .x2 = 0x0df0#32 := by
        rw [hlp8.1]
        vreg_norm
        exact hsp7
      have hws7_11 : slotVal ws7 11 = r + n256 := by
        unfold slotVal ws7
        rw [slotWords_setSlotWords hws5L hrnOutL (by decide) (by decide), ite_eq_left rfl, haddEq]
      vbne 0xb86, 2, 0xb4c, .x10, .x0, -58
      rw [ha0_8, RegFile.get_x0, evalWords32_constP,
        show evalWords32 (slotWords ws7 11) = r + n256 from hws7_11]
      by_cases hrnLtP : r + n256 < p256
      · rw [ite_eq_left hrnLtP, ite_eq_left (by decide : 1#32 ≠ 0#32)]
        have h7_keep : ∀ j, j < 11 → slotWords ws7 j = slotWords ws5 j := fun j hj => by
          dsimp only [ws7]
          rw [slotWords_setSlotWords hws5L hrnOutL (by decide) (by omega), ite_eq_right (by omega)]
        have h7_0 : slotWords ws7 0 = slotWords ws4 0 := (h7_keep 0 (by decide)).trans h5_0
        have h7_2 : slotWords ws7 2 = slotWords ws4 2 := (h7_keep 2 (by decide)).trans h5_2
        have h7_4 : slotWords ws7 4 = constR2pWords :=
          ((h7_keep 4 (by decide)).trans h5_4).trans hws4_4
        refine hCmpxOne d8 cal5 ws7 0#32 hcal5L hws7L
          (by unfold slotVal; rw [h7_0]; exact hws4_0L)
          (by unfold slotM slotVal; rw [h7_0]; exact hws4_M0)
          (by unfold slotM slotVal; rw [h7_2]; exact hws4_M2) h7_4
          (by rw [hws7_11]; exact hrnLtP) hsp8 (hd8m.symm ▸ hmem7M)
          (hd8m.symm ▸ hFro7.2) (hd8m.symm ▸ hFro7.1)
          (fun h => hrxModIff.mpr (by rwa [hws7_11] at h))
          fun d9 cal9 ws9 hcal9L hws9L hrxNeRN _ _ _ _ hsp9 hmem9 hro9 hF9 => ?_
        refine verifyStep_lw (pc := 0xb60) (sz := 4) (rd := .x13) (rs1 := .x2) (off := 524)
          (v := 0#32) (by decide)
          (by rw [hsp9, show (0x0df0#32 : BitVec 32) + (524 : Int64).toBitVec.setWidth 32 =
                0x0ffc#32 by decide]
              exact mainMem_hasFlag hmem9)
          (by rw [hsp9]; decide) ?_
        vbeq 0xb64, 2, 0xb88, .x13, .x0, 36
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
      rw [← hRef, hBad]
      rfl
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
        unfold ecdsaP256OnCurveB
        exact decide_eq_true hQon
      rw [decide_eq_true ⟨hr1, hrn, hs1, hsn⟩, hOnB]
      rfl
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
