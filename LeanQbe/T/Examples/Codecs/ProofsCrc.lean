/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.Program
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Codecs.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# CRC32C Weakest-Precondition Proofs (`Codecs.ProofsCrc`)

Full FrameCalc WP proofs (`<= std3`, `framecalc.check = true`) for:
* `crc32c_bit_byte` (`crc32cBitByte_wp`)
* `crc32c_init_slice8` (`crc32cInitSlice8_wp`)
* `crc32c_update_slice8` (`crc32cUpdateSlice8_wp`)
* `crc32c_bytes` (`crc32cBytes_wp`) — proving exact bitwise `crc32cSpec` equivalence for both the
  Slicing-by-8 path (`work_len >= 8192`) and bitwise fallback (`work_len < 8192`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

@[expose] public section

/-- Predicate asserting a 2048-word `i32` array matches `crc32cTable k j` (`k < 8, j < 256`). -/
def crc32cTblOk (ws : List (BitVec 32)) : Prop :=
  ws.length = 2048 ∧ ∀ k < 8, ∀ j < 256, ws.getD (256 * k + j) 0#32 = crc32cTable k j

/-- WP spec for `crc32c_bit_byte(crc, b)`. -/
def crc32cBitByteSpec : Spec [i32, i8] [i32]
  | (crc, b, ()), m, Q, _ => Q (crc32cByteBits crc ⟨b⟩, ()) m

/-- WP spec for `crc32c_init_slice8(tbl)`. -/
def crc32cInitSlice8Spec : Spec [i64] []
  | (tblPtr, ()), m, Q, _ =>
    ∃ (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      ws.length = 2048 ∧
      (array (t := i32) tblPtr ws ⋆ R) m ∧
      (∀ (ws' : List (BitVec 32)) (m' : Mem 64),
        crc32cTblOk ws' → (array (t := i32) tblPtr ws' ⋆ R) m' → Q () m')

/-- WP spec for `crc32c_update_slice8(crc, buf, len, tbl)`. -/
def crc32cUpdateSlice8Spec : Spec [i32, i64, i64, i64] [i32]
  | (crc, bufPtr, len, tblPtr, ()), m, Q, _ =>
    ∃ (bs : List UInt8) (ws : List (BitVec 32)) (R : Mem 64 → Prop),
      len.toNat ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      crc32cTblOk ws ∧
      (bytes bufPtr bs ⋆ array (t := i32) tblPtr ws ⋆ R) m ∧
      Q (crc32cBitUpdate crc (bs.take len.toNat), ()) m

/-- Canonical top-level WP spec for `crc32c_bytes(buf, len, work, work_len)`. -/
def crc32cBytesSpec : Spec [i64, i64, i64, i64] [i64]
  | (bufPtr, len, workPtr, workLen, ()), m, Q, _ =>
    ∃ (bs wb : List UInt8) (R : Mem 64 → Prop),
      len.toNat ≤ bs.length ∧ bs.length ≤ 2 ^ 64 ∧
      workLen.toNat ≤ wb.length ∧ wb.length ≤ 2 ^ 64 ∧
      (bytes bufPtr bs ⋆ bytes workPtr wb ⋆ R) m ∧
      (∀ (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (bytes bufPtr bs ⋆ bytes workPtr wb' ⋆ R) m' →
        Q ((crc32cSpec (bs.take len.toNat)).setWidth 64, ()) m')

end

public section

private theorem crc32c_step0Bit_c0 (c : BitVec 32) :
    (c >>> 1#32) ^^^ ((0#32 - (c &&& 1#32)) &&& 0x82F63B78#32) = crc32cStep0Bit c := by
  dsimp only [crc32cStep0Bit, crc32cPoly]
  have hmod : (c &&& 1#32).toNat = c.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hlsb : c.getLsbD 0 = decide (c.toNat % 2 = 1) := by
    rw [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one c.toNat with h0 | h1 <;> simp [*]
  rcases Nat.mod_two_eq_zero_or_one c.toNat with h0 | h1
  · rw [BitVec.eq_of_toNat_eq (show (c &&& 1#32).toNat = (0#32).toNat by simp [hmod, h0]), hlsb]
    simp [h0]
  · rw [BitVec.eq_of_toNat_eq (show (c &&& 1#32).toNat = (1#32).toNat by simp [hmod, h1]), hlsb]
    simp [h1]

/-- `crc32c_bit_byte` satisfies `crc32cBitByteSpec`. -/
theorem crc32cBitByte_wp (Γ : Env) :
    ∀ xs m Q X, crc32cBitByteSpec xs m Q X → Func.wp Γ crc32c_bit_byte_body xs m Q X := by
  rintro ⟨crc0, b8, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp crc32c_bit_byte_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i64])
        (fun (c, k, ()) ml =>
          ml = mem ∧ k.toNat ≤ 8 ∧
          c = crc32cStep0N k.toNat (crc0 ^^^ BitVec.setWidth 32 b8))
        (fun (_, k, ()) _ => 8 - k.toNat)
        (fun _ _ => ?_) (fun _ (c, k, ()) ml hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, by decide, rfl⟩
      · rcases hi with ⟨rfl, hk, rfl⟩
        sym =>
          fsteps
          · tactic => exact (ProofKit.bv64_step1_of_lt (by decide : 8 < 2 ^ 64) hc).2.2.1
          · tactic =>
              have hk1 : (k + 1).toNat = k.toNat + 1 :=
                (ProofKit.bv64_step1_of_lt (by decide : 8 < 2 ^ 64) hc).1
              refine ⟨rfl, (ProofKit.bv64_step1_of_lt (by decide : 8 < 2 ^ 64) hc).2.1, ?_⟩
              rw [hk1, Nat.add_comm, crc32cStep0N_add 1 k.toNat]
              exact crc32c_step0Bit_c0 _
          · tactic =>
              have hstep : crc32cStep0N 8 (crc0 ^^^ BitVec.setWidth 32 b8) =
                  crc32cByteBits crc0 ⟨b8⟩ := (crc32cByteBits_eq_step0 _ _).symm
              rw [ProofKit.nat_eq_of_le_not_lt hk hc, hstep]
              exact hQ

private theorem bv32_and255_lt (x : BitVec 32) : (x &&& 255#32).toNat < 256 := by
  rw [BitVec.toNat_and, show (255#32 : BitVec 32).toNat = 255 from rfl]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem crc32c_init_row0_step {ws : List (BitVec 32)} {i : BitVec 64}
    (hwsLen : ws.length = 2048) (hiLt : i.toNat < 256)
    (hT0 : ∀ j < i.toNat, ws.getD j 0#32 = crc32cTable 0 j) :
    ((i * 4#64).toNat / 4 < ws.length) ∧
    ∀ j < (i + 1#64).toNat,
      (ws.set ((i * 4#64).toNat / 4) (crc32cByteBits 0#32 ⟨BitVec.setWidth 8 i⟩)).getD j 0#32 =
        crc32cTable 0 j := by
  have hi64 : (i * 4#64).toNat / 4 = i.toNat := bv64_mul4_div4 (by omega)
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
  refine ⟨by rw [hi64, hwsLen]; omega, fun j hj => ?_⟩
  rw [hi64]; rw [hi1] at hj
  by_cases heq : j = i.toNat
  · subst heq
    rw [C0Grind.list_getD_set_eq (by omega)]
    simp only [crc32cByteBits_eq_step0, crc32cTable, BitVec.zero_xor]
    exact congrArg (crc32cStep0N 8) (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hiLt]))
  · rw [C0Grind.list_getD_set_ne (Ne.symm heq)]
    exact hT0 j (by omega)

private theorem crc32c_init_rowk_bnds {ws : List (BitVec 32)} {k j : BitVec 64}
    (hwsLen : ws.length = 2048) (hkGe : 1 ≤ k.toNat) (hkLt : k.toNat < 8) (hjLt : j.toNat < 256) :
    let pb := ((k * 256#64 - 256#64 + j) * 4#64).toNat / 4
    pb < ws.length ∧
    ∀ h : pb < ws.length, (ws[pb]'h &&& 255#32).toNat < ws.length ∧
      ((k * 256#64 + j) * 4#64).toNat / 4 < ws.length := by
  have hpb : ((k * 256#64 - 256#64 + j) * 4#64).toNat / 4 = 256 * (k.toNat - 1) + j.toNat := by
    rw [bv64_mul4_div4 (by bv_omega)]; bv_omega
  have hb : ((k * 256#64 + j) * 4#64).toNat / 4 = 256 * k.toNat + j.toNat := by
    rw [bv64_mul4_div4 (by bv_omega)]; bv_omega
  refine ⟨by rw [hpb, hwsLen]; omega, fun h => ⟨?_, by rw [hb, hwsLen]; omega⟩⟩
  have h256 := bv32_and255_lt (ws[((k * 256#64 - 256#64 + j) * 4#64).toNat / 4]'h)
  omega

private theorem crc32c_init_rowk_step {ws : List (BitVec 32)} {k j : BitVec 64}
    (hwsLen : ws.length = 2048) (hkGe : 1 ≤ k.toNat) (hkLt : k.toNat < 8) (hjLt : j.toNat < 256)
    (hPrev : ∀ r < k.toNat, ∀ c < 256, ws.getD (256 * r + c) 0#32 = crc32cTable r c)
    (hCur : ∀ c < j.toNat, ws.getD (256 * k.toNat + c) 0#32 = crc32cTable k.toNat c)
    (hpbLt : ((k * 256#64 - 256#64 + j) * 4#64).toNat / 4 < ws.length)
    (hlowLt : (ws[((k * 256#64 - 256#64 + j) * 4#64).toNat / 4]'hpbLt &&& 255#32).toNat <
      ws.length) :
    let v := (ws[((k * 256#64 - 256#64 + j) * 4#64).toNat / 4]'hpbLt >>> (8 : Nat)) ^^^
      ws[(ws[((k * 256#64 - 256#64 + j) * 4#64).toNat / 4]'hpbLt &&& 255#32).toNat]'hlowLt
    let ws' := ws.set (((k * 256#64 + j) * 4#64).toNat / 4) v
    (∀ r < k.toNat, ∀ c < 256, ws'.getD (256 * r + c) 0#32 = crc32cTable r c) ∧
    (∀ c < (j + 1#64).toNat, ws'.getD (256 * k.toNat + c) 0#32 = crc32cTable k.toNat c) := by
  intro v ws'
  have hpbIdx : ((k * 256#64 - 256#64 + j) * 4#64).toNat / 4 = 256 * (k.toNat - 1) + j.toNat := by
    rw [bv64_mul4_div4 (by bv_omega)]; bv_omega
  have hbIdx : ((k * 256#64 + j) * 4#64).toNat / 4 = 256 * k.toNat + j.toNat := by
    rw [bv64_mul4_div4 (by bv_omega)]; bv_omega
  have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat (by omega)
  let prevVal := ws.getD (256 * (k.toNat - 1) + j.toNat) 0#32
  have hprevEq : prevVal = crc32cTable (k.toNat - 1) j.toNat :=
    hPrev (k.toNat - 1) (by omega) j.toNat hjLt
  have hgetPrev : ws[((k * 256#64 - 256#64 + j) * 4#64).toNat / 4]'hpbLt = prevVal := by
    rw [← C0Grind.list_getD_eq_getElem hpbLt (d := 0#32), hpbIdx]
  have hlow256 := bv32_and255_lt prevVal
  have houter :
      ws[(ws[((k * 256#64 - 256#64 + j) * 4#64).toNat / 4]'hpbLt &&& 255#32).toNat]'hlowLt =
      crc32cTable 0 (prevVal &&& 0xFF#32).toNat := by
    rw [← C0Grind.list_getD_eq_getElem (d := 0#32), hgetPrev]
    simpa using hPrev 0 (by omega) (prevVal &&& 255#32).toNat hlow256
  refine ⟨fun r hr c hc => ?_, fun c hc => ?_⟩
  · dsimp only [ws']; rw [hbIdx, C0Grind.list_getD_set_ne (by omega)]; exact hPrev r hr c hc
  · rw [hj1] at hc; dsimp only [ws']; rw [hbIdx]
    by_cases hjc : c = j.toNat
    · subst hjc
      have hkEq : k.toNat = (k.toNat - 1) + 1 := by omega
      rw [C0Grind.list_getD_set_eq (by rw [hwsLen]; omega),
        show crc32cTable k.toNat j.toNat = crc32cTable ((k.toNat - 1) + 1) j.toNat by rw [← hkEq]]
      dsimp only [v]
      rw [houter, hgetPrev]
      simp only [crc32cTable, ← hprevEq, Nat.mod_eq_of_lt hlow256]
    · rw [C0Grind.list_getD_set_ne (by omega)]; exact hCur c (by omega)

private theorem crc32c_init_rowk_done {ws : List (BitVec 32)} {k j : BitVec 64}
    (hkLt : k.toNat < 8) (hjLe : j.toNat ≤ 256) (hjnlt : ¬ j.toNat < 256)
    (hPrev : ∀ r < k.toNat, ∀ c < 256, ws.getD (256 * r + c) 0#32 = crc32cTable r c)
    (hCur : ∀ c < j.toNat, ws.getD (256 * k.toNat + c) 0#32 = crc32cTable k.toNat c) :
    1 ≤ (k + 1#64).toNat ∧ (k + 1#64).toNat ≤ 8 ∧
    ∀ r < (k + 1#64).toNat, ∀ c < 256, ws.getD (256 * r + c) 0#32 = crc32cTable r c := by
  have hj256 := ProofKit.nat_eq_of_le_not_lt hjLe hjnlt
  have hk1 : (k + 1#64).toNat = k.toNat + 1 := bv64_add1_toNat (by omega)
  refine ⟨by rw [hk1]; omega, by rw [hk1]; omega, fun r hr c hc => ?_⟩
  rw [hk1] at hr
  by_cases hkr : r = k.toNat
  · subst hkr; exact hCur c (hj256 ▸ hc)
  · exact hPrev r (by omega) c hc

/-- `crc32c_init_slice8` satisfies `crc32cInitSlice8Spec`. -/
theorem crc32cInitSlice8_wp (Γ : Env)
    (hBit : Env.Has Γ "crc32c_bit_byte" crc32cBitByteSpec) :
    ∀ xs m Q X, crc32cInitSlice8Spec xs m Q X → Func.wp Γ crc32c_init_slice8_body xs m Q X := by
  rintro ⟨tblPtr, ⟨⟩⟩ mem Q X ⟨ws, R, hwsLen, hm, hQ⟩
  unfold Func.wp crc32c_init_slice8_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ws' : List (BitVec 32),
          ws'.length = 2048 ∧ i.toNat ≤ 256 ∧
          (array (t := i32) tblPtr ws' ⋆ R) ml ∧
          ∀ j < i.toNat, ws'.getD j 0#32 = crc32cTable 0 j)
        (fun (i, ()) _ => 256 - i.toNat)
        (fun _ _ => ?_) (fun _ (i, ()) ml hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨ws, hwsLen, by decide, hm, fun _ hj => by cases hj⟩
      · rcases hi with ⟨ws', hwsLen', hiLe, hm', hT0⟩
        sym =>
          fsteps_nogrp
          · fcall hBit
            fsteps
            · tactic => exact (ProofKit.bv64_step1_of_lt (by decide : 256 < 2 ^ 64) hc).2.2.1
            · tactic =>
                rename_i m_nxt pk pk_h hpk hm_nxt
                exact ⟨pk, hpk.trans hwsLen',
                  (ProofKit.bv64_step1_of_lt (by decide : 256 < 2 ^ 64) hc).2.1, hm_nxt,
                  pk_h ▸ (crc32c_init_row0_step hwsLen' hc hT0).2⟩
          · ftactic =>
              rw [ProofKit.nat_eq_of_le_not_lt hiLe hc] at hT0
              refine wp_loop_inv (ts := [i64])
                (fun (k, ()) ml2 => ∃ ws2 : List (BitVec 32),
                  ws2.length = 2048 ∧ 1 ≤ k.toNat ∧ k.toNat ≤ 8 ∧
                  (array (t := i32) tblPtr ws2 ⋆ R) ml2 ∧
                  ∀ r < k.toNat, ∀ j < 256, ws2.getD (256 * r + j) 0#32 = crc32cTable r j)
                (fun (k, ()) _ => 8 - k.toNat)
                (fun _ _ => ?_) (fun _ (k, ()) ml2 hk2 _ => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    exact ⟨ws', hwsLen', by decide, by decide, hm', fun r hr j hj => by
                      cases Nat.lt_one_iff.mp hr; simpa using hT0 j hj⟩
              · rcases hk2 with ⟨ws2, hwsLen2, hkGe, hkLe, hm2, hTk⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt : k.toNat < 8 := hc
                      refine wp_loop_inv (ts := [i64])
                        (fun (j, ()) ml3 => ∃ ws3 : List (BitVec 32),
                          ws3.length = 2048 ∧ j.toNat ≤ 256 ∧
                          (array (t := i32) tblPtr ws3 ⋆ R) ml3 ∧
                          (∀ r < k.toNat, ∀ c < 256,
                            ws3.getD (256 * r + c) 0#32 = crc32cTable r c) ∧
                          (∀ c < j.toNat,
                            ws3.getD (256 * k.toNat + c) 0#32 = crc32cTable k.toNat c))
                        (fun (j, ()) _ => 256 - j.toNat)
                        (fun _ _ => ?_) (fun _ (j, ()) ml3 hj3 _ => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            exact ⟨ws2, hwsLen2, by decide, hm2, hTk, fun _ h => by cases h⟩
                      · rcases hj3 with ⟨ws3, hwsLen3, hjLe, hm3, hPrev, hCur⟩
                        sym =>
                          fstep; fstep
                          · tactic =>
                              obtain ⟨hpbLt, hRest⟩ := crc32c_init_rowk_bnds hwsLen3 hkGe hkLt hc
                              sym =>
                                fstep; fstep; fstep; fstep; fstep; fstep
                                ftactic => obtain ⟨hlowLt, hsetLt⟩ := hRest hpbLt
                                fsteps
                                · tactic =>
                                    exact (ProofKit.bv64_step1_of_lt
                                      (by decide : 256 < 2 ^ 64) hc).2.2.1
                                · tactic =>
                                    rename_i m_nxt pk pk_h hpk hm_nxt
                                    obtain ⟨hPrev', hCur'⟩ := crc32c_init_rowk_step hwsLen3 hkGe
                                      hkLt hc hPrev hCur hpbLt hlowLt
                                    exact ⟨pk, hpk.trans hwsLen3,
                                      (ProofKit.bv64_step1_of_lt (by decide : 256 < 2 ^ 64) hc).2.1,
                                      hm_nxt, pk_h ▸ hPrev', pk_h ▸ hCur'⟩
                          · fsteps
                            · tactic =>
                                exact (ProofKit.bv64_step1_of_lt
                                  (by decide : 8 < 2 ^ 64) hkLt).2.2.1
                            · tactic =>
                                obtain ⟨hk1Ge, hk1Le, hTk'⟩ :=
                                  crc32c_init_rowk_done hkLt hjLe hc hPrev hCur
                                exact ⟨ws3, hwsLen3, hk1Ge, hk1Le, hm3, hTk'⟩
                  · tactic =>
                      rw [ProofKit.nat_eq_of_le_not_lt hkLe hc] at hTk
                      exact hQ ws2 ml2 ⟨hwsLen2, hTk⟩ hm2

private theorem list_drop_take8 (bs : List UInt8) (idx : Nat) (hb : idx + 8 ≤ bs.length) :
    (bs.drop idx).take 8 =
      [bs[idx], bs[idx + 1], bs[idx + 2], bs[idx + 3],
       bs[idx + 4], bs[idx + 5], bs[idx + 6], bs[idx + 7]] := by
  have d0 : bs.drop idx = bs[idx] :: bs.drop (idx + 1) := List.drop_eq_getElem_cons (by omega)
  have d1 : bs.drop (idx + 1) = bs[idx + 1] :: bs.drop (idx + 2) :=
    List.drop_eq_getElem_cons (by omega)
  have d2 : bs.drop (idx + 2) = bs[idx + 2] :: bs.drop (idx + 3) :=
    List.drop_eq_getElem_cons (by omega)
  have d3 : bs.drop (idx + 3) = bs[idx + 3] :: bs.drop (idx + 4) :=
    List.drop_eq_getElem_cons (by omega)
  have d4 : bs.drop (idx + 4) = bs[idx + 4] :: bs.drop (idx + 5) :=
    List.drop_eq_getElem_cons (by omega)
  have d5 : bs.drop (idx + 5) = bs[idx + 5] :: bs.drop (idx + 6) :=
    List.drop_eq_getElem_cons (by omega)
  have d6 : bs.drop (idx + 6) = bs[idx + 6] :: bs.drop (idx + 7) :=
    List.drop_eq_getElem_cons (by omega)
  have d7 : bs.drop (idx + 7) = bs[idx + 7] :: bs.drop (idx + 8) :=
    List.drop_eq_getElem_cons (by omega)
  rw [d0, List.take_succ_cons, d1, List.take_succ_cons, d2, List.take_succ_cons,
    d3, List.take_succ_cons, d4, List.take_succ_cons, d5, List.take_succ_cons,
    d6, List.take_succ_cons, d7, List.take_succ_cons, List.take_zero]

private theorem bv64_ofInt_ofBytes_take8 (bs : List UInt8) (idx : Nat)
    (hb : idx + 8 ≤ bs.length) :
    let q := BitVec.ofInt 64 (Int.ofBytes ((bs.drop idx).take 8))
    let w0 := BitVec.ofNat 32
      ((bs[idx]'(by omega)).toNat + 256 * ((bs[idx + 1]'(by omega)).toNat +
        256 * ((bs[idx + 2]'(by omega)).toNat + 256 * (bs[idx + 3]'(by omega)).toNat)))
    let w1 := BitVec.ofNat 32
      ((bs[idx + 4]'(by omega)).toNat + 256 * ((bs[idx + 5]'(by omega)).toNat +
        256 * ((bs[idx + 6]'(by omega)).toNat + 256 * (bs[idx + 7]'(by omega)).toNat)))
    BitVec.setWidth 32 q = w0 ∧ BitVec.setWidth 32 (q >>> 32#64) = w1 := by
  have htake := list_drop_take8 bs idx hb
  let lo := bs[idx].toNat + 256 * (bs[idx + 1].toNat +
    256 * (bs[idx + 2].toNat + 256 * bs[idx + 3].toNat))
  let hi := bs[idx + 4].toNat + 256 * (bs[idx + 5].toNat +
    256 * (bs[idx + 6].toNat + 256 * bs[idx + 7].toNat))
  have hlo : lo < 2 ^ 32 := by
    have := bs[idx].toNat_lt; have := bs[idx + 1].toNat_lt
    have := bs[idx + 2].toNat_lt; have := bs[idx + 3].toNat_lt
    dsimp only [lo]; omega
  have hhi : hi < 2 ^ 32 := by
    have := bs[idx + 4].toNat_lt; have := bs[idx + 5].toNat_lt
    have := bs[idx + 6].toNat_lt; have := bs[idx + 7].toNat_lt
    dsimp only [hi]; omega
  have hof : Int.ofBytes ((bs.drop idx).take 8) = ((lo + 2 ^ 32 * hi : Nat) : Int) := by
    rw [htake]; simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, lo, hi]; omega
  have hq : BitVec.ofInt 64 (Int.ofBytes ((bs.drop idx).take 8)) =
      BitVec.ofNat 64 (lo + 2 ^ 32 * hi) := by rw [hof, BitVec.ofInt_natCast]
  rw [hq]
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lo + 2 ^ 32 * hi < 2 ^ 64),
      Nat.mod_eq_of_lt hlo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [BitVec.toNat_setWidth, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : lo + 2 ^ 32 * hi < 2 ^ 64),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.mod_eq_of_lt hhi]

private theorem bv32_shr24_lt_256 (x : BitVec 32) : (x >>> (24 : Nat)).toNat < 256 := by
  have hx := x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

private theorem bv64_tbl_off_addr_eq (tblPtr : BitVec 64) (k : Nat) (hk : k < 8)
    (y : BitVec 32) (hy : y.toNat < 256) :
    tblPtr + (BitVec.ofNat 64 (256 * k) + BitVec.setWidth 64 y) * 4 =
      tblPtr + BitVec.ofNat 64 (i32.bytes * (256 * k + y.toNat)) := by
  rw [show i32.bytes = 4 from rfl]; congr 1; apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.setWidth 64 y).toNat = y.toNat := LeanQbe.T.FC.bv32_setWidth64_toNat y
  have h2 : (BitVec.ofNat 64 (256 * k) + BitVec.setWidth 64 y).toNat = 256 * k + y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h2, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem wp_load_crc_tbl {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a offBv : BitVec 64} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    (k : Nat) (y : BitVec 32) (kCont : Val i32 → Expr Val Cont rs)
    (hk8 : k < 8) (hoff : offBv = BitVec.ofNat 64 (256 * k)) (hy : y.toNat < 256)
    (hTbl : crc32cTblOk ws) (hm : (array (t := i32) a ws ⋆ R) m)
    (hk : ∀ v : Val i32, v = crc32cTable k y.toNat → wp Γ Q X (kCont v) m) :
    wp Γ Q X (.load i32 (.var (a + (offBv + BitVec.setWidth 64 y) * 4)) kCont) m := by
  subst hoff
  have hlt : 256 * k + y.toNat < ws.length := by rw [hTbl.1]; omega
  exact wp_load_array (t := i32) (by decide) (bv64_tbl_off_addr_eq a k hk8 y hy) hlt hm
    (hk _ ((list_getD_eq_getElem ws 0#32 hlt).symm.trans (hTbl.2 k hk8 y.toNat hy)))

private theorem wp_load_crc_tbl0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    (y : BitVec 32) (kCont : Val i32 → Expr Val Cont rs) (hy : y.toNat < 256)
    (hTbl : crc32cTblOk ws) (hm : (array (t := i32) a ws ⋆ R) m)
    (hk : ∀ v : Val i32, v = crc32cTable 0 y.toNat → wp Γ Q X (kCont v) m) :
    wp Γ Q X (.load i32 (.var (a + BitVec.setWidth 64 y * 4)) kCont) m := by
  have hlt : y.toNat < ws.length := by rw [hTbl.1]; omega
  have haddr : a + BitVec.setWidth 64 y * 4 = a + BitVec.ofNat 64 (i32.bytes * y.toNat) := by
    simpa using bv64_tbl_off_addr_eq a 0 (by decide) y hy
  exact wp_load_array (t := i32) (by decide) haddr hlt hm
    (hk _ ((list_getD_eq_getElem ws 0#32 hlt).symm.trans
      (by simpa using hTbl.2 0 (by decide) y.toNat hy)))

private theorem crc32cBitUpdate_take_succ (c : BitVec 32) (bs : List UInt8) {i : Nat}
    (hi : i < bs.length) :
    crc32cBitUpdate c (bs.take (i + 1)) = crc32cByteBits (crc32cBitUpdate c (bs.take i)) bs[i] := by
  dsimp only [crc32cBitUpdate]
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl

private theorem crc32cBitUpdate_take_add8 (c : BitVec 32) (bs : List UInt8) {i : Nat}
    (hi : i + 8 ≤ bs.length) :
    crc32cBitUpdate c (bs.take (i + 8)) =
      crc32cBitUpdate (crc32cBitUpdate c (bs.take i))
        [bs[i], bs[i + 1], bs[i + 2], bs[i + 3], bs[i + 4], bs[i + 5], bs[i + 6], bs[i + 7]] := by
  have hs : bs.take (i + 8) = bs.take i ++ (bs.drop i).take 8 := by
    rw [← List.take_append_drop i (bs.take (i + 8)), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take, show i + 8 - i = 8 by omega]
  rw [hs, list_drop_take8 bs i hi]
  exact List.foldl_append

private theorem crc32cBitUpdate_byte_step (c : BitVec 32) (bs : List UInt8) {len i : BitVec 64}
    (hlen : len.toNat ≤ bs.length) (hilt : i.toNat < len.toNat) :
    crc32cByteBits (crc32cBitUpdate c ((bs.take len.toNat).take i.toNat))
      ⟨BitVec.ofInt 8 (Int.ofBytes ((bs.drop i.toNat).take 1))⟩ =
      crc32cBitUpdate c ((bs.take len.toNat).take (i + 1).toNat) := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
  have hs : i.toNat < bs.length := Nat.lt_of_lt_of_le hilt hlen
  rw [hi1, List.take_take, Nat.min_eq_left (Nat.le_of_lt hilt),
    List.take_take, Nat.min_eq_left (by omega : i.toNat + 1 ≤ len.toNat),
    crc32cBitUpdate_take_succ c bs hs, FC.ofInt_ofBytes_take1 bs i.toNat hs]

private theorem crc32c_slice8_step_eq (crc0 : BitVec 32) (bs : List UInt8) {len idx : BitVec 64}
    (hlen : len.toNat ≤ bs.length) (h8 : idx.toNat + 8 ≤ len.toNat) :
    let q := BitVec.ofInt 64 (Int.ofBytes ((bs.drop idx.toNat).take 8))
    let d0 := crc32cBitUpdate crc0 ((bs.take len.toNat).take idx.toNat) ^^^ BitVec.setWidth 32 q
    let d1 := BitVec.setWidth 32 (q >>> 32#64)
    (((((((crc32cTable 7 (d0 &&& 255#32).toNat ^^^
      crc32cTable 6 ((d0 >>> 8#32) &&& 255#32).toNat) ^^^
      crc32cTable 5 ((d0 >>> 16#32) &&& 255#32).toNat) ^^^
      crc32cTable 4 (d0 >>> (24 : Nat)).toNat) ^^^
      crc32cTable 3 (d1 &&& 255#32).toNat) ^^^
      crc32cTable 2 ((d1 >>> 8#32) &&& 255#32).toNat) ^^^
      crc32cTable 1 ((d1 >>> 16#32) &&& 255#32).toNat) ^^^
      crc32cTable 0 (d1 >>> (24 : Nat)).toNat) =
      crc32cBitUpdate crc0 ((bs.take len.toNat).take (idx + 8#64).toNat) := by
  have hbs8 : idx.toNat + 8 ≤ bs.length := Nat.le_trans h8 hlen
  have hidx8 : (idx + 8).toNat = idx.toNat + 8 :=
    (ProofKit.bv64_stepK_of_le (k := 8) len.isLt h8 (by decide)).1
  dsimp only
  change _ = crc32cBitUpdate crc0 ((bs.take len.toNat).take (idx + 8).toNat)
  rw [hidx8, List.take_take, Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ 8) h8),
    List.take_take, Nat.min_eq_left h8,
    crc32cBitUpdate_take_add8 crc0 bs hbs8, ← crc32cSlice8Step_eq_bitUpdate]
  obtain ⟨hw0, hw1⟩ := bv64_ofInt_ofBytes_take8 bs idx.toNat hbs8
  dsimp only [crc32cSlice8Step]
  rw [← hw0, ← hw1]; simp [BitVec.ushiftRight_eq']

/-- `crc32c_update_slice8` satisfies `crc32cUpdateSlice8Spec`. -/
theorem crc32cUpdateSlice8_wp (Γ : Env)
    (hBit : Env.Has Γ "crc32c_bit_byte" crc32cBitByteSpec) :
    ∀ xs m Q X, crc32cUpdateSlice8Spec xs m Q X →
      Func.wp Γ crc32c_update_slice8_body xs m Q X := by
  rintro ⟨crc0, bufPtr, len, tblPtr, ⟨⟩⟩ mem Q X
    ⟨bs, ws, R, hlen, hfit, hTblOk, hm, hQ⟩
  unfold Func.wp crc32c_update_slice8_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i64])
        (fun (c, idx, ()) ml =>
          ml = mem ∧ idx.toNat ≤ len.toNat ∧
          c = crc32cBitUpdate crc0 ((bs.take len.toNat).take idx.toNat))
        (fun (_, idx, ()) _ => len.toNat - idx.toNat)
        (fun _ _ => ?_) (fun _ (c, idx, ()) ml hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, rfl⟩
      · rcases hi with ⟨rfl, hidxLe, rfl⟩
        sym =>
          fstep; fstep; fstep; fstep
          · tactic =>
              have h8 : idx.toNat + 8 ≤ len.toNat :=
                (ProofKit.raw_sub64_ge_iff hidxLe len.isLt).mp hc
              have hbs8 : idx.toNat + 8 ≤ bs.length := Nat.le_trans h8 hlen
              have hmArr : (array (t := i32) tblPtr ws ⋆ (bytes bufPtr bs ⋆ R)) ml := by
                framecalc using hm
              clear hm; dsimp only [Prod.fst]
              sym =>
                fsteps_nogrp
                tactic =>
                  dsimp only [Arg.val, Prod.fst]
                  refine wp_load_crc_tbl 7 _ _ (by decide) rfl (bv32_and255_lt _) hTblOk hmArr
                    fun _ h => ?_
                  subst h; sym =>
                    fsteps_nogrp
                    tactic =>
                      dsimp only [Arg.val, Prod.fst]
                      refine wp_load_crc_tbl 6 _ _ (by decide) rfl (bv32_and255_lt _) hTblOk hmArr
                        fun _ h => ?_
                      subst h; sym =>
                        fsteps_nogrp
                        tactic =>
                          dsimp only [Arg.val, Prod.fst]
                          refine wp_load_crc_tbl 5 _ _ (by decide) rfl (bv32_and255_lt _) hTblOk
                            hmArr fun _ h => ?_
                          subst h; sym =>
                            fsteps_nogrp
                            tactic =>
                              dsimp only [Arg.val, Prod.fst]
                              refine wp_load_crc_tbl 4 _ _ (by decide) rfl (bv32_shr24_lt_256 _)
                                hTblOk hmArr fun _ h => ?_
                              subst h; sym =>
                                fsteps_nogrp
                                tactic =>
                                  dsimp only [Arg.val, Prod.fst]
                                  refine wp_load_crc_tbl 3 _ _ (by decide) rfl (bv32_and255_lt _)
                                    hTblOk hmArr fun _ h => ?_
                                  subst h; sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      dsimp only [Arg.val, Prod.fst]
                                      refine wp_load_crc_tbl 2 _ _ (by decide) rfl
                                        (bv32_and255_lt _) hTblOk hmArr fun _ h => ?_
                                      subst h; sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          dsimp only [Arg.val, Prod.fst]
                                          refine wp_load_crc_tbl 1 _ _ (by decide) rfl
                                            (bv32_and255_lt _) hTblOk hmArr fun _ h => ?_
                                          subst h; sym =>
                                            fsteps_nogrp
                                            tactic =>
                                              dsimp only [Arg.val, Prod.fst]
                                              refine wp_load_crc_tbl0 _ _ (bv32_shr24_lt_256 _)
                                                hTblOk hmArr fun _ hld0 => ?_
                                              subst hld0; sym =>
                                                fsteps_nogrp
                                                · tactic =>
                                                    exact (ProofKit.bv64_stepK_of_le (k := 8)
                                                      len.isLt h8 (by decide)).2.2.1
                                                · tactic =>
                                                    exact ⟨rfl, (ProofKit.bv64_stepK_of_le (k := 8)
                                                      len.isLt h8 (by decide)).2.1,
                                                      crc32c_slice8_step_eq crc0 bs hlen h8⟩
          · ftactic =>
              refine wp_loop_inv (ts := [i32, i64])
                (fun (c1, i, ()) ml2 =>
                  ml2 = ml ∧ i.toNat ≤ len.toNat ∧
                  c1 = crc32cBitUpdate crc0 ((bs.take len.toNat).take i.toNat))
                (fun (_, i, ()) _ => len.toNat - i.toNat)
                (fun _ _ => ?_) (fun _ (c1, i, ()) ml2 hi2 _ => ?_)
              · sym => fsteps; tactic => exact ⟨rfl, hidxLe, rfl⟩
              · rcases hi2 with ⟨rfl, hiLe, rfl⟩
                sym =>
                  fsteps
                  · fcall hBit
                    fsteps
                    · tactic => exact (ProofKit.bv64_step1_bv hc).2.2.1
                    · tactic =>
                        exact ⟨rfl, (ProofKit.bv64_step1_bv hc).2.1,
                          crc32cBitUpdate_byte_step crc0 bs hlen hc⟩
                  · tactic =>
                      rw [ProofKit.nat_eq_of_le_not_lt hiLe hc, List.take_take, Nat.min_self]
                      exact hQ

private theorem bv32_xor_allOnes_eq_not (x : BitVec 32) : x ^^^ 0xFFFFFFFF#32 = ~~~x := by
  ext i hi; simp only [BitVec.getElem_xor, BitVec.getElem_not,
    show (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 from rfl,
    BitVec.getElem_allOnes, Bool.xor_true]

private theorem crc32c_work_carve {workPtr bufPtr : BitVec 64} {bs wb : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hwl8192 : 8192 ≤ wb.length) (hwbFit : wb.length ≤ 2 ^ 64)
    (hm : (bytes bufPtr bs ⋆ bytes workPtr wb ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = 2048 ∧ (array (t := i32) workPtr ws ⋆ bytes bufPtr bs ⋆
      bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R) m := by
  have hm1 : ((bytes workPtr (wb.take 8192)) ⋆
      (bytes bufPtr bs ⋆ bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R)) m := by
    rw [FC.bytes_prefix workPtr wb 8192 hwl8192 hwbFit] at hm; framecalc using hm
  have htakeLen : (wb.take 8192).length = 4 * 2048 := List.length_take_of_le hwl8192
  rcases sep_iff.mp hm1 with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨ws, hwsL, hwsM⟩ :=
    RegionBytes.region_to_array_i32 2048 (by decide) (htakeLen ▸ bytes_to_region hl)
  have hm2 := sep_iff.mpr ⟨ml, mr, hun, hdisj, hwsM, hr⟩
  exact ⟨ws, hwsL, by framecalc using hm2⟩

private theorem crc32c_work_rejoin {workPtr bufPtr : BitVec 64} {bs wb : List UInt8}
    {ws' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hws : ws'.length = 2048)
    (h8192 : 8192 ≤ wb.length) (hwbFit : wb.length ≤ 2 ^ 64)
    (hm : (array (t := i32) workPtr ws' ⋆ (bytes bufPtr bs ⋆
      (bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R))) m) :
    ∃ wb' : List UInt8, wb'.length = wb.length ∧ (bytes bufPtr bs ⋆ bytes workPtr wb' ⋆ R) m := by
  have ⟨tblB, htblL, hm1⟩ : ∃ tblB : List UInt8, tblB.length = 8192 ∧
      (bytes workPtr tblB ⋆ (bytes bufPtr bs ⋆
        (bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R))) m := by
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    obtain ⟨tb, htbL, htbM⟩ := RegionBytes.array_i32_to_bytes_ex workPtr ws' (by omega) hl
    exact ⟨tb, by rw [htbL, hws], sep_iff.mpr ⟨ml, mr, hun, hdisj, htbM, hr⟩⟩
  have hm2 : ((bytes workPtr tblB ⋆ bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192)) ⋆
      (bytes bufPtr bs ⋆ R)) m := by framecalc using hm1
  rcases sep_iff.mp hm2 with ⟨mL, mR, hun, hdisj, hmL, hmR⟩
  have hfit2 : tblB.length + (wb.drop 8192).length ≤ 2 ^ 64 := by
    simp only [htblL, List.length_drop]; omega
  have hm3 := sep_iff.mpr ⟨mL, mR, hun, hdisj,
    FC.bytes_append_imp_len workPtr tblB (wb.drop 8192) 8192 htblL hfit2 mL hmL, hmR⟩
  exact ⟨tblB ++ wb.drop 8192, by simp [htblL]; omega, by framecalc using hm3⟩

/-- `crc32c_bytes` satisfies `crc32cBytesSpec`. -/
theorem crc32cBytes_wp (Γ : Env) (hBit : Env.Has Γ "crc32c_bit_byte" crc32cBitByteSpec)
    (hInit : Env.Has Γ "crc32c_init_slice8" crc32cInitSlice8Spec)
    (hUpd : Env.Has Γ "crc32c_update_slice8" crc32cUpdateSlice8Spec) :
    ∀ xs m Q X, crc32cBytesSpec xs m Q X → Func.wp Γ crc32c_bytes_body xs m Q X := by
  rintro ⟨bufPtr, len, workPtr, workLen, ⟨⟩⟩ mem Q X ⟨bs, wb, R, hlen, hbsFit, hwl, hwbFit, hm, hQ⟩
  unfold Func.wp crc32c_bytes_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group
        (fun (c, ()) ml => ∃ wb' : List UInt8, wb'.length = wb.length ∧
          (bytes bufPtr bs ⋆ bytes workPtr wb' ⋆ R) ml ∧
          c = crc32cBitUpdate 0xFFFFFFFF#32 (bs.take len.toNat))
        (fun _ (c, ()) ml ⟨wb', hwl', hm', hc⟩ => by
          sym =>
            fsteps
            tactic =>
              rw [hc, show (4294967295 : BitVec 32) = 0xFFFFFFFF#32 from rfl,
                bv32_xor_allOnes_eq_not]
              exact hQ wb' ml hwl' hm')
        (fun _ _ => ?_)
      sym =>
        fsteps
        · ftactic =>
            have hwl8192 : 8192 ≤ wb.length := Nat.le_trans hc hwl
            obtain ⟨ws, hwsLen, hm3⟩ := crc32c_work_carve hwl8192 hwbFit hm
            clear hm
          fcall hInit
          rename_i ws' m1 hTbl'
          fcall hUpd
          fsteps
          tactic =>
            obtain ⟨wb', hwl', hjoin⟩ := crc32c_work_rejoin hTbl'.1 hwl8192 hwbFit hm
            exact ⟨wb', hwl', hjoin, rfl⟩
        · ftactic =>
            refine wp_loop_inv (ts := [i32, i64])
              (fun (c, i, ()) ml =>
                ml = mem ∧ i.toNat ≤ len.toNat ∧
                c = crc32cBitUpdate 0xFFFFFFFF#32 ((bs.take len.toNat).take i.toNat))
              (fun (_, i, ()) _ => len.toNat - i.toNat)
              (fun _ _ => ?_) (fun _ (c, i, ()) ml hi _ => ?_)
            · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, rfl⟩
            · rcases hi with ⟨rfl, hiLe, rfl⟩
              sym =>
                fsteps
                · fcall hBit
                  fsteps
                  · tactic => exact (ProofKit.bv64_step1_bv hc).2.2.1
                  · tactic =>
                      exact ⟨rfl, (ProofKit.bv64_step1_bv hc).2.1,
                        crc32cBitUpdate_byte_step _ bs hlen hc⟩
                · tactic =>
                    rw [ProofKit.nat_eq_of_le_not_lt hiLe hc, List.take_take, Nat.min_self]
                    exact ⟨wb, rfl, hm, rfl⟩

end

end LeanQbe.T.Examples.Codecs
