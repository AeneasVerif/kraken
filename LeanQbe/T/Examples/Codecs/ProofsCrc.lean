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

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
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
  · have ha : c &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by simp [hmod, h0])
    rw [ha, hlsb]
    simp [h0]
  · have ha : c &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by simp [hmod, h1])
    rw [ha, hlsb]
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
        (fun J hJ => ?_)
        (fun J (c, k, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, by decide, rfl⟩
      · rcases hi with ⟨rfl, hk, rfl⟩
        sym =>
          fsteps
          · tactic =>
              change k.toNat < 8 at hc
              have hk1 : (k + 1).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              omega
          · tactic =>
              change k.toNat < 8 at hc
              have hk1 : (k + 1).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨rfl, by omega, ?_⟩
              rw [hk1, show k.toNat + 1 = 1 + k.toNat by omega, crc32cStep0N_add 1 k.toNat]
              dsimp only [crc32cStep0N]
              exact crc32c_step0Bit_c0 _
          · tactic =>
              change ¬ k.toNat < 8 at hc
              have hk8 : k.toNat = 8 := by omega
              have hstep : crc32cStep0N 8 (crc0 ^^^ BitVec.setWidth 32 b8) =
                  crc32cByteBits crc0 ⟨b8⟩ := by
                rw [crc32cByteBits_eq_step0]
                rfl
              rw [hk8, hstep]
              exact hQ

private theorem list_getD_set_i32_self (ws : List (BitVec 32)) (i : Nat) (v : BitVec 32)
    (hi : i < ws.length) :
    (ws.set i v).getD i 0#32 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_getD_set_i32_ne (ws : List (BitVec 32)) {i j : Nat} (v : BitVec 32)
    (hne : j ≠ i) :
    (ws.set i v).getD j 0#32 = ws.getD j 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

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
        (fun J hJ => ?_)
        (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ws, hwsLen, by decide, hm, fun j hj => by simp at hj⟩
      · rcases hi with ⟨ws', hwsLen', hiLe, hm', hT0⟩
        sym =>
          fsteps_nogrp
          · fcall hBit
            fsteps
            · tactic =>
                change i.toNat < 256 at hc
                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                omega
            · tactic =>
                change i.toNat < 256 at hc
                have hiLt : i.toNat < 256 := hc
                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hi64 : (i * 4#64).toNat / 4 = i.toNat := by
                  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                  omega
                rename_i m_nxt pk pk_h hpk hm_nxt
                refine ⟨pk, by rw [hpk, hwsLen'], by omega, hm_nxt, ?_⟩
                intro j hj
                rw [pk_h, hi64]
                rw [hi1] at hj
                by_cases heq : j = i.toNat
                · subst heq
                  rw [list_getD_set_i32_self _ _ _ (by omega)]
                  simp only [crc32cByteBits_eq_step0, crc32cTable, BitVec.zero_xor]
                  congr 1
                  apply BitVec.eq_of_toNat_eq
                  simp [Nat.mod_eq_of_lt hiLt]
                · rw [list_getD_set_i32_ne _ _ heq]
                  exact hT0 j (by omega)
          · ftactic =>
              change ¬ i.toNat < 256 at hc
              have hi256 : i.toNat = 256 := by omega
              rw [hi256] at hT0
              refine wp_loop_inv (ts := [i64])
                (fun (k, ()) ml2 => ∃ ws2 : List (BitVec 32),
                  ws2.length = 2048 ∧ 1 ≤ k.toNat ∧ k.toNat ≤ 8 ∧
                  (array (t := i32) tblPtr ws2 ⋆ R) ml2 ∧
                  ∀ r < k.toNat, ∀ j < 256, ws2.getD (256 * r + j) 0#32 = crc32cTable r j)
                (fun (k, ()) _ => 8 - k.toNat)
                (fun J2 hJ2 => ?_)
                (fun J2 (k, ()) ml2 hk2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    exact ⟨ws', hwsLen', by decide, by decide, hm', fun r hr j hj => by
                      change r < 1 at hr
                      have : r = 0 := by omega
                      subst this; simpa using hT0 j hj⟩
              · rcases hk2 with ⟨ws2, hwsLen2, hkGe, hkLe, hm2, hTk⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change k.toNat < 8 at hc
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
                        (fun J3 hJ3 => ?_)
                        (fun J3 (j, ()) ml3 hj3 ih3 => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            exact ⟨ws2, hwsLen2, by decide, hm2, hTk, fun c hc => by simp at hc⟩
                      · rcases hj3 with ⟨ws3, hwsLen3, hjLe, hm3, hPrev, hCur⟩
                        sym =>
                          fsteps
                          · tactic =>
                              change j.toNat < 256 at hc
                              have hj1 : (j + 1).toNat = j.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              omega
                          · tactic =>
                              change j.toNat < 256 at hc
                              have hjLt : j.toNat < 256 := hc
                              rename_i pk hpk m_nxt pk_h hm_nxt
                              have hj1 : (j + 1).toNat = j.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              have hpbIdx :
                                  ((k * 256#64 - 256#64 + j) * 4#64).toNat / 4 =
                                    256 * (k.toNat - 1) + j.toNat := by
                                have hk0 : (256#64 : BitVec 64).toNat = 256 := rfl
                                have hk4 : (4#64 : BitVec 64).toNat = 4 := rfl
                                have hmul : (k * 256#64).toNat = k.toNat * 256 := by
                                  rw [BitVec.toNat_mul, hk0, Nat.mod_eq_of_lt (by omega)]
                                have hsub : (k * 256#64 - 256#64).toNat = k.toNat * 256 - 256 := by
                                  rw [BitVec.toNat_sub_of_le
                                      (BitVec.le_def.mpr (by rw [hmul, hk0]; omega)),
                                    hmul, hk0]
                                have hadd : (k * 256#64 - 256#64 + j).toNat =
                                    k.toNat * 256 - 256 + j.toNat := by
                                  rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]
                                rw [BitVec.toNat_mul, hadd, hk4, Nat.mod_eq_of_lt (by omega)]
                                omega
                              have hbIdx :
                                  ((k * 256#64 + j) * 4#64).toNat / 4 =
                                    256 * k.toNat + j.toNat := by
                                have hk0 : (256#64 : BitVec 64).toNat = 256 := rfl
                                have hk4 : (4#64 : BitVec 64).toNat = 4 := rfl
                                have hmul : (k * 256#64).toNat = k.toNat * 256 := by
                                  rw [BitVec.toNat_mul, hk0, Nat.mod_eq_of_lt (by omega)]
                                have hadd : (k * 256#64 + j).toNat = k.toNat * 256 + j.toNat := by
                                  rw [BitVec.toNat_add, hmul, Nat.mod_eq_of_lt (by omega)]
                                rw [BitVec.toNat_mul, hadd, hk4, Nat.mod_eq_of_lt (by omega)]
                                omega
                              have hprev_eq : ws3.getD (256 * (k.toNat - 1) + j.toNat) 0#32 =
                                  crc32cTable (k.toNat - 1) j.toNat :=
                                hPrev (k.toNat - 1) (by omega) j.toNat hjLt
                              let prevVal := ws3.getD (256 * (k.toNat - 1) + j.toNat) 0#32
                              have hlow_lt : (prevVal &&& 255#32).toNat < 256 := by
                                rw [BitVec.toNat_and,
                                  show (255#32 : BitVec 32).toNat = 255 from rfl]
                                have hand_le := Nat.and_le_right (n := prevVal.toNat) (m := 255)
                                omega
                              have hlow_eq :
                                  ws3.getD ((prevVal &&& 255#32).setWidth 64).toNat 0#32 =
                                    crc32cTable 0 (prevVal &&& 0xFF#32).toNat := by
                                have hlt64 : (prevVal &&& 255#32).toNat < 2 ^ 64 := by
                                  have hlt_255 := (prevVal &&& 255#32).isLt; omega
                                have hz : 256 * 0 + (prevVal &&& 255#32).toNat =
                                    ((prevVal &&& 255#32).setWidth 64).toNat := by
                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64, Nat.mul_zero,
                                    Nat.zero_add]
                                rw [← hz]
                                exact hPrev 0 (by omega) _ hlow_lt
                              refine ⟨pk, by rw [hpk, hwsLen3], by omega, hm_nxt, ?_, ?_⟩
                              · intro r hr c hc2
                                rw [pk_h, hbIdx, list_getD_set_i32_ne _ _ (by omega)]
                                exact hPrev r hr c hc2
                              · intro c hc2
                                rw [hj1] at hc2
                                rw [pk_h, hbIdx]
                                by_cases hjc : c = j.toNat
                                · subst hjc
                                  have hkEq : k.toNat = (k.toNat - 1) + 1 := by omega
                                  have hget_ws3 : ∀ (a : Nat) (ha : a < ws3.length)
                                      (hab : a = 256 * (k.toNat - 1) + j.toNat),
                                      ws3[a]'ha = prevVal := by
                                    intro a ha hab
                                    subst hab
                                    change ws3[256 * (k.toNat - 1) + j.toNat]'ha =
                                      ws3.getD (256 * (k.toNat - 1) + j.toNat) 0#32
                                    rw [List.getD_eq_getElem?_getD,
                                      List.getElem?_eq_getElem ha]
                                    rfl
                                  have hget_ws3_low : ∀ (a : Nat) (ha : a < ws3.length)
                                      (hab : a = (prevVal &&& 255#32).toNat),
                                      ws3[a]'ha = crc32cTable 0 (prevVal &&& 0xFF#32).toNat := by
                                    intro a ha hab
                                    subst hab
                                    rw [← hlow_eq]
                                    have hlt_sw : (BitVec.setWidth 64 (prevVal &&& 255#32)).toNat =
                                        (prevVal &&& 255#32).toNat := by
                                      have hlt_255 := (prevVal &&& 255#32).isLt
                                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                    rw [hlt_sw, List.getD_eq_getElem?_getD,
                                      List.getElem?_eq_getElem ha]
                                    rfl
                                  rw [list_getD_set_i32_self _ _ _ (by rw [hwsLen3]; omega)]
                                  rw [show crc32cTable k.toNat j.toNat =
                                    crc32cTable ((k.toNat - 1) + 1) j.toNat by rw [← hkEq]]
                                  simp only [crc32cTable]
                                  have hidx_lt :
                                      ((k * 256#64 - 256#64 + j) * 4#64).toNat / 4 <
                                        ws3.length := by
                                    rw [hpbIdx, hwsLen3]; omega
                                  have houter : ws3[(ws3[((k * 256#64 - 256#64 + j) *
                                      4#64).toNat / 4]'hidx_lt &&& 255#32).toNat]'(by
                                      rw [hget_ws3 _ hidx_lt hpbIdx, hwsLen3]; omega) =
                                      crc32cTable 0 (prevVal &&& 0xFF#32).toNat :=
                                    hget_ws3_low _ _ (by rw [hget_ws3 _ _ hpbIdx])
                                  rw [houter, hget_ws3 _ _ hpbIdx, ← hprev_eq]
                                  simp [crc32cTable, prevVal,
                                    List.getD_eq_getElem?_getD]
                                · rw [list_getD_set_i32_ne _ _ (by omega)]
                                  exact hCur c (by omega)
                          · tactic =>
                              change ¬ j.toNat < 256 at hc
                              have hk1 : (k + 1).toNat = k.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              omega
                          · tactic =>
                              change ¬ j.toNat < 256 at hc
                              have hj256 : j.toNat = 256 := by omega
                              have hk1 : (k + 1).toNat = k.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine ⟨ws3, hwsLen3, by omega, by omega, hm3, ?_⟩
                              intro r hr c hc2
                              rw [hk1] at hr
                              by_cases hkr : r = k.toNat
                              · subst hkr; exact hCur c (by omega)
                              · exact hPrev r (by omega) c hc2
                  · tactic =>
                      change ¬ k.toNat < 8 at hc
                      have hk8 : k.toNat = 8 := by omega
                      rw [hk8] at hTk
                      exact hQ ws2 ml2 ⟨hwsLen2, hTk⟩ hm2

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
  have hd0 : bs.drop idx = bs[idx] :: bs.drop (idx + 1) := List.drop_eq_getElem_cons (by omega)
  have hd1 : bs.drop (idx + 1) = bs[idx + 1] :: bs.drop (idx + 2) :=
    List.drop_eq_getElem_cons (by omega)
  have hd2 : bs.drop (idx + 2) = bs[idx + 2] :: bs.drop (idx + 3) :=
    List.drop_eq_getElem_cons (by omega)
  have hd3 : bs.drop (idx + 3) = bs[idx + 3] :: bs.drop (idx + 4) :=
    List.drop_eq_getElem_cons (by omega)
  have hd4 : bs.drop (idx + 4) = bs[idx + 4] :: bs.drop (idx + 5) :=
    List.drop_eq_getElem_cons (by omega)
  have hd5 : bs.drop (idx + 5) = bs[idx + 5] :: bs.drop (idx + 6) :=
    List.drop_eq_getElem_cons (by omega)
  have hd6 : bs.drop (idx + 6) = bs[idx + 6] :: bs.drop (idx + 7) :=
    List.drop_eq_getElem_cons (by omega)
  have hd7 : bs.drop (idx + 7) = bs[idx + 7] :: bs.drop (idx + 8) :=
    List.drop_eq_getElem_cons (by omega)
  have htake : (bs.drop idx).take 8 =
      [bs[idx], bs[idx + 1], bs[idx + 2], bs[idx + 3],
       bs[idx + 4], bs[idx + 5], bs[idx + 6], bs[idx + 7]] := by
    rw [hd0, List.take_succ_cons, hd1, List.take_succ_cons, hd2, List.take_succ_cons,
      hd3, List.take_succ_cons, hd4, List.take_succ_cons, hd5, List.take_succ_cons,
      hd6, List.take_succ_cons, hd7, List.take_succ_cons, List.take_zero]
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
    rw [htake]
    simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, lo, hi]
    omega
  have hq : BitVec.ofInt 64 (Int.ofBytes ((bs.drop idx).take 8)) =
      BitVec.ofNat 64 (lo + 2 ^ 32 * hi) := by
    rw [hof, BitVec.ofInt_natCast]
  rw [hq]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lo + 2 ^ 32 * hi < 2 ^ 64),
      Nat.mod_eq_of_lt hlo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : lo + 2 ^ 32 * hi < 2 ^ 64),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.mod_eq_of_lt hhi]

private theorem bv8_ofInt_ofBytes_take1 (bs : List UInt8) {i : Nat} (hi : i < bs.length) :
    (BitVec.ofInt 8 (Int.ofBytes ((bs.drop i).take 1))).toNat = bs[i].toNat := by
  have hd : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd, List.take_succ_cons, List.take_zero]
  simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bs[i].toNat_lt]

private theorem bv32_shr24_lt_256 (x : BitVec 32) : (x >>> (24 : Nat)).toNat < 256 := by
  have hx := x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_tbl_off_addr_eq (tblPtr : BitVec 64) (off : Nat)
    (hoff : off + 256 ≤ 2048) (x : BitVec 32) :
    tblPtr + (BitVec.ofNat 64 off + BitVec.setWidth 64 (x >>> (24 : Nat))) * 4 =
      tblPtr + BitVec.ofNat 64 (i32.bytes * (off + (x >>> (24 : Nat)).toNat)) := by
  have hx := bv32_shr24_lt_256 x
  have hbytes : i32.bytes = 4 := rfl
  rw [hbytes]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.setWidth 64 (x >>> (24 : Nat))).toNat = (x >>> (24 : Nat)).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 off + BitVec.setWidth 64 (x >>> (24 : Nat))).toNat =
      off + (x >>> (24 : Nat)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h2, BitVec.toNat_ofNat,
    show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem bv64_tbl_zero_addr_eq (tblPtr : BitVec 64) (x : BitVec 32) :
    tblPtr + BitVec.setWidth 64 (x >>> (24 : Nat)) * 4 =
      tblPtr + BitVec.ofNat 64 (i32.bytes * (x >>> (24 : Nat)).toNat) := by
  have h := bv64_tbl_off_addr_eq tblPtr 0 (by decide) x
  simpa using h

private theorem wp_load_array_i32_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    (off : Nat) (x : BitVec 32) (kCont : Val i32 → Expr Val Cont rs)
    (hoff : off + 256 ≤ 2048) (hlen : ws.length = 2048)
    (hm : (array (t := i32) a ws ⋆ R) m)
    (hk : ∀ v : Val i32, v = ws.getD (off + (x >>> (24 : Nat)).toNat) 0#32 →
      wp Γ Q X (kCont v) m) :
    wp Γ Q X (.load i32 (.var (a + (BitVec.ofNat 64 off +
      BitVec.setWidth 64 (x >>> (24 : Nat))) * 4)) kCont) m :=
  have hlt : off + (x >>> (24 : Nat)).toNat < ws.length := by
    have := bv32_shr24_lt_256 x; omega
  wp_load_array (t := i32) (by decide)
    (bv64_tbl_off_addr_eq a off hoff x) hlt hm
    (hk ws[off + (x >>> (24 : Nat)).toNat]
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl))

private theorem wp_load_array_i32_zero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    (x : BitVec 32) (kCont : Val i32 → Expr Val Cont rs)
    (hlen : ws.length = 2048) (hm : (array (t := i32) a ws ⋆ R) m)
    (hk : ∀ v : Val i32, v = ws.getD ((x >>> (24 : Nat)).toNat) 0#32 →
      wp Γ Q X (kCont v) m) :
    wp Γ Q X (.load i32 (.var (a + BitVec.setWidth 64 (x >>> (24 : Nat)) * 4)) kCont) m :=
  have hlt : (x >>> (24 : Nat)).toNat < ws.length := by
    have := bv32_shr24_lt_256 x; omega
  wp_load_array (t := i32) (by decide)
    (bv64_tbl_zero_addr_eq a x) hlt hm
    (hk ws[(x >>> (24 : Nat)).toNat]
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl))

private theorem ws_tbl_getElem_eq {ws : List (BitVec 32)}
    (hlen : ws.length = 2048)
    (hTbl : ∀ k < 8, ∀ j < 256, ws.getD (256 * k + j) 0#32 = crc32cTable k j)
    (k : Nat) (hk : k < 8) (y : BitVec 32)
    (hlt : ((BitVec.ofNat 64 (256 * k) + BitVec.setWidth 64 (y &&& 255#32)) * 4#64).toNat / 4 <
      ws.length) :
    ws[((BitVec.ofNat 64 (256 * k) + BitVec.setWidth 64 (y &&& 255#32)) * 4#64).toNat / 4]'hlt =
      crc32cTable k (y &&& 255#32).toNat := by
  have hy : (y &&& 255#32).toNat < 256 := by
    rw [BitVec.toNat_and, show (255#32 : BitVec 32).toNat = 255 from rfl]
    have hand := Nat.and_le_right (n := y.toNat) (m := 255); omega
  have hsw : (BitVec.setWidth 64 (y &&& 255#32)).toNat = (y &&& 255#32).toNat := by
    have hlt64 : (y &&& 255#32).toNat < 2 ^ 64 := by
      have hy32 := (y &&& 255#32).isLt; omega
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
  have hidx : ((BitVec.ofNat 64 (256 * k) + BitVec.setWidth 64 (y &&& 255#32)) * 4#64).toNat / 4 =
      256 * k + (y &&& 255#32).toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hsw,
      show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [hidx]
  rw [← hTbl k hk _ hy, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hlen]; omega)]
  rfl

private theorem ws_tbl0_shr24_getElem_eq {ws : List (BitVec 32)}
    (hTbl : ∀ k < 8, ∀ j < 256, ws.getD (256 * k + j) 0#32 = crc32cTable k j)
    (y : BitVec 32) (hlt : (y >>> (24 : Nat)).toNat < ws.length) :
    ws[(y >>> (24 : Nat)).toNat]'hlt = crc32cTable 0 (y >>> (24 : Nat)).toNat := by
  have hy := bv32_shr24_lt_256 y
  have hget : ws.getD (y >>> (24 : Nat)).toNat 0#32 = ws[(y >>> (24 : Nat)).toNat]'hlt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  have h0 := hTbl 0 (by decide) _ hy
  rw [Nat.mul_zero, Nat.zero_add, hget] at h0
  exact h0

private theorem crc32cBitUpdate_take_succ (c : BitVec 32) (bs : List UInt8) {i : Nat}
    (hi : i < bs.length) :
    crc32cBitUpdate c (bs.take (i + 1)) = crc32cByteBits (crc32cBitUpdate c (bs.take i)) bs[i] := by
  dsimp only [crc32cBitUpdate]
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

private theorem crc32cBitUpdate_take_add8 (c : BitVec 32) (bs : List UInt8) {i : Nat}
    (hi : i + 8 ≤ bs.length) :
    crc32cBitUpdate c (bs.take (i + 8)) =
      crc32cBitUpdate (crc32cBitUpdate c (bs.take i))
        [bs[i], bs[i + 1], bs[i + 2], bs[i + 3], bs[i + 4], bs[i + 5], bs[i + 6], bs[i + 7]] := by
  have h1 : bs.take (i + 8) = bs.take i ++
      [bs[i], bs[i + 1], bs[i + 2], bs[i + 3], bs[i + 4], bs[i + 5], bs[i + 6], bs[i + 7]] := by
    have hs : bs.take (i + 8) = bs.take i ++ (bs.drop i).take 8 := by
      rw [← List.take_append_drop i (bs.take (i + 8)), List.take_take, Nat.min_eq_left (by omega),
        List.drop_take, show i + 8 - i = 8 by omega]
    rw [hs]
    congr 1
    have hd0 : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have hd1 : bs.drop (i + 1) = bs[i + 1] :: bs.drop (i + 2) :=
      List.drop_eq_getElem_cons (by omega)
    have hd2 : bs.drop (i + 2) = bs[i + 2] :: bs.drop (i + 3) :=
      List.drop_eq_getElem_cons (by omega)
    have hd3 : bs.drop (i + 3) = bs[i + 3] :: bs.drop (i + 4) :=
      List.drop_eq_getElem_cons (by omega)
    have hd4 : bs.drop (i + 4) = bs[i + 4] :: bs.drop (i + 5) :=
      List.drop_eq_getElem_cons (by omega)
    have hd5 : bs.drop (i + 5) = bs[i + 5] :: bs.drop (i + 6) :=
      List.drop_eq_getElem_cons (by omega)
    have hd6 : bs.drop (i + 6) = bs[i + 6] :: bs.drop (i + 7) :=
      List.drop_eq_getElem_cons (by omega)
    have hd7 : bs.drop (i + 7) = bs[i + 7] :: bs.drop (i + 8) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hd0, List.take_succ_cons, hd1, List.take_succ_cons, hd2, List.take_succ_cons,
      hd3, List.take_succ_cons, hd4, List.take_succ_cons, hd5, List.take_succ_cons,
      hd6, List.take_succ_cons, hd7, List.take_succ_cons, List.take_zero]
  rw [h1]
  exact List.foldl_append

/-- `crc32c_update_slice8` satisfies `crc32cUpdateSlice8Spec`. -/
theorem crc32cUpdateSlice8_wp (Γ : Env)
    (hBit : Env.Has Γ "crc32c_bit_byte" crc32cBitByteSpec) :
    ∀ xs m Q X, crc32cUpdateSlice8Spec xs m Q X →
      Func.wp Γ crc32c_update_slice8_body xs m Q X := by
  rintro ⟨crc0, bufPtr, len, tblPtr, ⟨⟩⟩ mem Q X
    ⟨bs, ws, R, hlen, hfit, hTblOk, hm, hQ⟩
  rcases hTblOk with ⟨hwsLen, hTbl⟩
  unfold Func.wp crc32c_update_slice8_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i64])
        (fun (c, idx, ()) ml =>
          ml = mem ∧ idx.toNat ≤ len.toNat ∧
          c = crc32cBitUpdate crc0 ((bs.take len.toNat).take idx.toNat))
        (fun (_, idx, ()) _ => len.toNat - idx.toNat)
        (fun J hJ => ?_)
        (fun J (c, idx, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, rfl⟩
      · rcases hi with ⟨rfl, hidxLe, rfl⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              change 8 ≤ (2 ^ 64 - idx.toNat + len.toNat) % 2 ^ 64 at hc
              have h8 : idx.toNat + 8 ≤ len.toNat := by omega
              have hmArr : (array (t := i32) tblPtr ws ⋆ (bytes bufPtr bs ⋆ R)) ml := by
                framecalc using hm
              clear hm
              dsimp only [Arg.val, Prod.fst]
              refine wp_load_array_i32_off 1024 _ _ (by decide) hwsLen hmArr (fun v0 hv0 => ?_)
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hidx1 : (idx + 8).toNat = idx.toNat + 8 := by
                      rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    omega
                · tactic =>
                    have hbs8 : idx.toNat + 8 ≤ bs.length := by omega
                    have hidx1 : (idx + 8).toNat = idx.toNat + 8 := by
                      rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨rfl, by omega, ?_⟩
                    rw [hidx1]
                    have htake8 : (bs.take len.toNat).take (idx.toNat + 8) =
                        bs.take (idx.toNat + 8) := by
                      rw [List.take_take, Nat.min_eq_left h8]
                    have htakei : (bs.take len.toNat).take idx.toNat =
                        bs.take idx.toNat := by
                      rw [List.take_take, Nat.min_eq_left (by omega)]
                    rw [htake8, htakei, crc32cBitUpdate_take_add8 crc0 bs hbs8,
                      ← crc32cSlice8Step_eq_bitUpdate]
                    obtain ⟨hw0, hw1⟩ := bv64_ofInt_ofBytes_take8 bs idx.toNat hbs8
                    dsimp only [crc32cSlice8Step]
                    rw [hv0, ← hw0, ← hw1]
                    dsimp +zetaDelta only
                    rw [htakei]
                    simp only [
                      show (1792#64 : BitVec 64) = BitVec.ofNat 64 (256 * 7) from rfl,
                      show (1536#64 : BitVec 64) = BitVec.ofNat 64 (256 * 6) from rfl,
                      show (1280#64 : BitVec 64) = BitVec.ofNat 64 (256 * 5) from rfl,
                      show (768#64 : BitVec 64) = BitVec.ofNat 64 (256 * 3) from rfl,
                      show (512#64 : BitVec 64) = BitVec.ofNat 64 (256 * 2) from rfl,
                      show (256#64 : BitVec 64) = BitVec.ofNat 64 (256 * 1) from rfl]
                    rw [ws_tbl_getElem_eq hwsLen hTbl 7 (by decide),
                      ws_tbl_getElem_eq hwsLen hTbl 6 (by decide),
                      ws_tbl_getElem_eq hwsLen hTbl 5 (by decide),
                      ws_tbl_getElem_eq hwsLen hTbl 3 (by decide),
                      ws_tbl_getElem_eq hwsLen hTbl 2 (by decide),
                      ws_tbl_getElem_eq hwsLen hTbl 1 (by decide),
                      ws_tbl0_shr24_getElem_eq hTbl]
                    have hshr0 := bv32_shr24_lt_256
                      (crc32cBitUpdate crc0 (bs.take idx.toNat) ^^^ BitVec.setWidth 32
                        (BitVec.ofInt 64 (Int.ofBytes ((bs.drop idx.toNat).take 8))))
                    rw [show 1024 + ((crc32cBitUpdate crc0 (bs.take idx.toNat) ^^^
                          BitVec.setWidth 32 (BitVec.ofInt 64 (Int.ofBytes
                            ((bs.drop idx.toNat).take 8)))) >>> (24 : Nat)).toNat =
                        256 * 4 + ((crc32cBitUpdate crc0 (bs.take idx.toNat) ^^^
                          BitVec.setWidth 32 (BitVec.ofInt 64 (Int.ofBytes
                            ((bs.drop idx.toNat).take 8)))) >>> (24 : Nat)).toNat
                          from by omega,
                      ← hTbl 4 (by omega) _ hshr0]
                    simp [BitVec.ushiftRight_eq']
          · ftactic =>
              have hrem8 : ¬ (len.toNat - idx.toNat ≥ 8) := by bv_omega
              refine wp_loop_inv (ts := [i32, i64])
                (fun (c1, i, ()) ml2 =>
                  ml2 = ml ∧ i.toNat ≤ len.toNat ∧
                  c1 = crc32cBitUpdate crc0 ((bs.take len.toNat).take i.toNat))
                (fun (_, i, ()) _ => len.toNat - i.toNat)
                (fun J2 hJ2 => ?_)
                (fun J2 (c1, i, ()) ml2 hi2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨rfl, hidxLe, rfl⟩
              · rcases hi2 with ⟨rfl, hiLe, rfl⟩
                sym =>
                  fsteps
                  · fcall hBit
                    fsteps
                    · tactic =>
                        have hilt : i.toNat < len.toNat := by bv_omega
                        have hi1 : (i + 1).toNat = i.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        omega
                    · tactic =>
                        have hilt : i.toNat < len.toNat := by bv_omega
                        have hi1 : (i + 1).toNat = i.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        refine ⟨rfl, by omega, ?_⟩
                        rw [hi1]
                        have ht1 : (bs.take len.toNat).take (i.toNat + 1) =
                            bs.take (i.toNat + 1) := by
                          rw [List.take_take, Nat.min_eq_left (by omega)]
                        have ht0 : (bs.take len.toNat).take i.toNat = bs.take i.toNat := by
                          rw [List.take_take, Nat.min_eq_left (by omega)]
                        rw [ht1, ht0, crc32cBitUpdate_take_succ crc0 bs (by omega)]
                        congr 1
                        exact UInt8.toNat_inj.mp (bv8_ofInt_ofBytes_take1 bs (by omega))
                  · tactic =>
                      have hieq : i.toNat = len.toNat := by bv_omega
                      rw [hieq, List.take_take, Nat.min_self]
                      exact hQ

private theorem bv32_xor_allOnes_eq_not (x : BitVec 32) :
    x ^^^ 0xFFFFFFFF#32 = ~~~x := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_not,
    show (0xFFFFFFFF#32 : BitVec 32) = BitVec.allOnes 32 from rfl,
    BitVec.getElem_allOnes, Bool.xor_true]

private theorem crc32c_work_rejoin {workPtr bufPtr : BitVec 64} {bs wb : List UInt8}
    {ws' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hws : ws'.length = 2048) (h8192 : 8192 ≤ wb.length) (hwbFit : wb.length ≤ 2 ^ 64)
    (hm : (array (t := i32) workPtr ws' ⋆ (bytes bufPtr bs ⋆
      (bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R))) m) :
    ∃ wb' : List UInt8, wb'.length = wb.length ∧
      (bytes bufPtr bs ⋆ bytes workPtr wb' ⋆ R) m := by
  have ⟨tblB, htblL, hm1⟩ : ∃ tblB : List UInt8, tblB.length = 8192 ∧
      (bytes workPtr tblB ⋆ (bytes bufPtr bs ⋆
        (bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R))) m := by
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    obtain ⟨tb, htbL, htbM⟩ := RegionBytes.array_i32_to_bytes_ex workPtr ws' (by omega) hl
    exact ⟨tb, by rw [htbL, hws], sep_iff.mpr ⟨ml, mr, hun, hdisj, htbM, hr⟩⟩
  have hm2 : ((bytes workPtr tblB ⋆ bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192)) ⋆
      (bytes bufPtr bs ⋆ R)) m := by
    framecalc using hm1
  rcases sep_iff.mp hm2 with ⟨mL, mR, hun, hdisj, hmL, hmR⟩
  have hfit2 : tblB.length + (wb.drop 8192).length ≤ 2 ^ 64 := by
    simp only [htblL, List.length_drop]; omega
  have hjoin : bytes workPtr (tblB ++ wb.drop 8192) mL :=
    FC.bytes_append_imp_len workPtr tblB (wb.drop 8192) 8192 htblL hfit2 mL hmL
  have hm3 : (bytes workPtr (tblB ++ wb.drop 8192) ⋆ (bytes bufPtr bs ⋆ R)) m :=
    sep_iff.mpr ⟨mL, mR, hun, hdisj, hjoin, hmR⟩
  refine ⟨tblB ++ wb.drop 8192, by simp [htblL]; omega, ?_⟩
  framecalc using hm3

/-- `crc32c_bytes` satisfies `crc32cBytesSpec`. -/
theorem crc32cBytes_wp (Γ : Env)
    (hBit : Env.Has Γ "crc32c_bit_byte" crc32cBitByteSpec)
    (hInit : Env.Has Γ "crc32c_init_slice8" crc32cInitSlice8Spec)
    (hUpd : Env.Has Γ "crc32c_update_slice8" crc32cUpdateSlice8Spec) :
    ∀ xs m Q X, crc32cBytesSpec xs m Q X → Func.wp Γ crc32c_bytes_body xs m Q X := by
  rintro ⟨bufPtr, len, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨bs, wb, R, hlen, hbsFit, hwl, hwbFit, hm, hQ⟩
  unfold Func.wp crc32c_bytes_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group
        (fun (c, ()) ml => ∃ wb' : List UInt8,
          wb'.length = wb.length ∧
          (bytes bufPtr bs ⋆ bytes workPtr wb' ⋆ R) ml ∧
          c = crc32cBitUpdate 0xFFFFFFFF#32 (bs.take len.toNat))
        (fun B (c, ()) ml ⟨wb', hwl', hm', hc⟩ => by
          sym =>
            fsteps
            tactic =>
              rw [hc, show (4294967295 : BitVec 32) = 0xFFFFFFFF#32 from rfl,
                bv32_xor_allOnes_eq_not]
              exact hQ wb' ml hwl' hm')
        (fun B hB => ?_)
      sym =>
        fsteps
        · ftactic =>
            have hwl8192 : 8192 ≤ wb.length := by bv_omega
            have hpref := FC.bytes_prefix workPtr wb 8192 hwl8192 hwbFit
            have hm1 : ((bytes workPtr (wb.take 8192)) ⋆
                (bytes bufPtr bs ⋆
                  bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R)) mem := by
              rw [hpref] at hm
              framecalc using hm
            have htakeLen : (wb.take 8192).length = 4 * 2048 := by
              rw [List.length_take_of_le hwl8192]
            have ⟨ws, hwsLen, hm2⟩ : ∃ ws : List (BitVec 32), ws.length = 2048 ∧
                (array (t := i32) workPtr ws ⋆ (bytes bufPtr bs ⋆
                  bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R)) mem := by
              rcases sep_iff.mp hm1 with ⟨ml, mr, hun, hdisj, hl, hr⟩
              obtain ⟨ws, hwsL, hwsM⟩ :=
                RegionBytes.region_to_array_i32 2048 (by decide) (htakeLen ▸ bytes_to_region hl)
              exact ⟨ws, hwsL, sep_iff.mpr ⟨ml, mr, hun, hdisj, hwsM, hr⟩⟩
            have hm3 : (array (t := i32) workPtr ws ⋆ bytes bufPtr bs ⋆
                bytes (workPtr + BitVec.ofNat 64 8192) (wb.drop 8192) ⋆ R) mem := by
              framecalc using hm2
            clear hm hm1 hm2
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
              (fun J2 hJ2 => ?_)
              (fun J2 (c, i, ()) ml hi ih => ?_)
            · sym =>
                fsteps
                tactic => exact ⟨rfl, Nat.zero_le _, rfl⟩
            · rcases hi with ⟨rfl, hiLe, rfl⟩
              sym =>
                fsteps
                · fcall hBit
                  fsteps
                  · tactic =>
                      have hilt : i.toNat < len.toNat := by bv_omega
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      omega
                  · tactic =>
                      have hilt : i.toNat < len.toNat := by bv_omega
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      refine ⟨rfl, by omega, ?_⟩
                      rw [hi1]
                      have ht1 : (bs.take len.toNat).take (i.toNat + 1) =
                          bs.take (i.toNat + 1) := by
                        rw [List.take_take, Nat.min_eq_left (by omega)]
                      have ht0 : (bs.take len.toNat).take i.toNat = bs.take i.toNat := by
                        rw [List.take_take, Nat.min_eq_left (by omega)]
                      rw [ht1, ht0, crc32cBitUpdate_take_succ _ bs (by omega)]
                      congr 1
                      exact UInt8.toNat_inj.mp (bv8_ofInt_ofBytes_take1 bs (by omega))
                · tactic =>
                    have hieq : i.toNat = len.toNat := by bv_omega
                    rw [hieq, List.take_take, Nat.min_self]
                    exact ⟨wb, rfl, hm, rfl⟩

end

end LeanQbe.T.Examples.Codecs
