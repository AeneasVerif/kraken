/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Bytestring
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Soundness & Round-Trip Proofs for `CbsSpec` / `CbbSpec` (`Proofs.Ref.Bytestring`)

Extracted zero-axiom (`<= std3`, `0` sorry, `0` `public section`) short-input, sticky-error,
capacity-overflow, and big-endian round-trip theorems for `BoringSsl.Ref.Bytestring`.
Re-exported under `LeanQbe.T.Examples.BoringSsl.Spec` for drop-in compatibility.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Ref

public theorem CbsSpec.getU8_short_none : (CbsSpec.init []).getU8 = none := rfl

public theorem CbsSpec.getU16_short_none (bs : List UInt8) (h : bs.length < 2) :
    (CbsSpec.init bs).getU16 = none := by
  rcases bs with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h; omega

public theorem CbsSpec.getU24_short_none (bs : List UInt8) (h : bs.length < 3) :
    (CbsSpec.init bs).getU24 = none := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp at h; omega

public theorem CbsSpec.getBytes_short_none (bs : List UInt8) (n : Nat) (h : bs.length < n) :
    (CbsSpec.init bs).getBytes n = none := by
  simp [CbsSpec.init, CbsSpec.getBytes, show ¬ n ≤ bs.length by omega]

public theorem CbbSpec.addBytes_overflow_fail_closed (c : CbbSpec) (data : List UInt8)
    (hno : c.pendingChild? = none) (herr : c.err = false)
    (hovf : data.length > c.cap - c.buf.length) :
    let r := c.addBytes data
    r.1 = false ∧ r.2.err = true ∧ r.2.finish = none := by
  simp [CbbSpec.addBytes, CbbSpec.finish, hno, herr, hovf]

public theorem CbbSpec.err_sticky (c : CbbSpec) (data : List UInt8) (herr : c.err = true) :
    (c.addBytes data).1 = false ∧ (c.addBytes data).2.err = true ∧ c.finish = none := by
  simp [CbbSpec.addBytes, CbbSpec.finish, herr]

public theorem CbsSpec.getU8_addU8_roundtrip (v : UInt8) (tail : List UInt8) :
    (CbsSpec.init ([v] ++ tail)).getU8 = some (v, CbsSpec.init tail) := rfl

public theorem CbsSpec.getU16_addU16_roundtrip (v : UInt16) (tail : List UInt8) :
    (CbsSpec.init (encodeU16BE v.toNat ++ tail)).getU16 = some (v, CbsSpec.init tail) := by
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  simp only [CbsSpec.init, CbsSpec.getU16, encodeU16BE, List.cons_append, List.nil_append]
  congr 1; apply Prod.ext
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [UInt16.toNat_toBitVec, UInt16.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]
    omega
  · rfl

public theorem CbsSpec.getU24_addU24_roundtrip (v : UInt32) (hv : v.toNat < 2 ^ 24)
    (tail : List UInt8) :
    (CbsSpec.init (encodeU24BE v.toNat ++ tail)).getU24 = some (v, CbsSpec.init tail) := by
  simp only [CbsSpec.init, CbsSpec.getU24, encodeU24BE, List.cons_append, List.nil_append]
  congr 1; apply Prod.ext
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]
    omega
  · rfl

public theorem CbsSpec.getBytes_append_roundtrip (xs tail : List UInt8) :
    (CbsSpec.init (xs ++ tail)).getBytes xs.length =
      some (CbsSpec.init xs, CbsSpec.init tail) := by
  simp [CbsSpec.init, CbsSpec.getBytes]

public theorem CbsSpec.cbb_u8_len_prefixed_roundtrip (data tail : List UInt8) (cap : Nat)
    (hdata : data.length < 256) (hcap : 1 + data.length ≤ cap) :
    let (ok, c) := (CbbSpec.initFixed cap).addU8LenPrefixed data
    ok = true ∧ ∃ out, c.finish = some out ∧
      (CbsSpec.init (out ++ tail)).getU8LenPrefixed =
        some (CbsSpec.init data, CbsSpec.init tail) := by
  have h1 : (CbbSpec.initFixed cap).openChild 1 =
      (true, { buf := [0], cap := cap, err := false, pendingChild? := some (0, 1) }) := by
    simp [CbbSpec.initFixed, CbbSpec.openChild, show ¬ (1 > cap) by omega]
  have h2 : ({ buf := [0], cap := cap, err := false, pendingChild? := some (0, 1) } :
      CbbSpec).childAddBytes data =
      (true, { buf := 0 :: data, cap := cap, err := false, pendingChild? := some (0, 1) }) := by
    simp [CbbSpec.childAddBytes, show ¬ (data.length > cap - 1) by omega]
  have h3 : ({ buf := 0 :: data, cap := cap, err := false, pendingChild? := some (0, 1) } :
      CbbSpec).flush =
      (true, { buf := UInt8.ofNat data.length :: data, cap := cap, err := false,
               pendingChild? := none }) := by
    simp [CbbSpec.flush, show ¬ (data.length ≥ 256) by omega]
  dsimp only [CbbSpec.addU8LenPrefixed]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  refine ⟨rfl, UInt8.ofNat data.length :: data, rfl, ?_⟩
  simp [CbsSpec.init, CbsSpec.getU8LenPrefixed, CbsSpec.getU8, CbsSpec.getBytes,
    Nat.mod_eq_of_lt hdata]

public theorem CbsSpec.cbb_u16_len_prefixed_roundtrip (data tail : List UInt8) (cap : Nat)
    (hdata : data.length < 65536) (hcap : 2 + data.length ≤ cap) :
    let (ok, c) := (CbbSpec.initFixed cap).addU16LenPrefixed data
    ok = true ∧ ∃ out, c.finish = some out ∧
      (CbsSpec.init (out ++ tail)).getU16LenPrefixed =
        some (CbsSpec.init data, CbsSpec.init tail) := by
  have h1 : (CbbSpec.initFixed cap).openChild 2 =
      (true, { buf := [0, 0], cap := cap, err := false, pendingChild? := some (0, 2) }) := by
    simp [CbbSpec.initFixed, CbbSpec.openChild, show ¬ (2 > cap) by omega]
  have h2 : ({ buf := [0, 0], cap := cap, err := false, pendingChild? := some (0, 2) } :
      CbbSpec).childAddBytes data =
      (true, { buf := 0 :: 0 :: data, cap := cap, err := false,
               pendingChild? := some (0, 2) }) := by
    simp [CbbSpec.childAddBytes, show ¬ (data.length > cap - 2) by omega]
  have h3 : ({ buf := 0 :: 0 :: data, cap := cap, err := false, pendingChild? := some (0, 2) } :
      CbbSpec).flush =
      (true, { buf := encodeU16BE data.length ++ data, cap := cap, err := false,
               pendingChild? := none }) := by
    simp only [CbbSpec.flush, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      show ¬ (0 + 2 > data.length + 1 + 1) by omega,
      show data.length + 1 + 1 - (0 + 2) = data.length by omega,
      show ¬ (data.length ≥ 256 ^ 2) by omega, show (2 == 1) = false by decide,
      beq_self_eq_true, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero]
  dsimp only [CbbSpec.addU16LenPrefixed]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  refine ⟨rfl, encodeU16BE data.length ++ data, rfl, ?_⟩
  rw [List.append_assoc]
  have hu := CbsSpec.getU16_addU16_roundtrip (UInt16.ofNat data.length) (data ++ tail)
  have huNat : (UInt16.ofNat data.length).toNat = data.length := by
    simp only [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hdata]
  rw [huNat] at hu
  dsimp only [CbsSpec.getU16LenPrefixed]
  rw [hu]
  simp [CbsSpec.getBytes, CbsSpec.init, huNat]

#assert_std3 CbsSpec.getU8_short_none
#assert_std3 CbsSpec.getU16_short_none
#assert_std3 CbsSpec.getU24_short_none
#assert_std3 CbsSpec.getBytes_short_none
#assert_std3 CbbSpec.addBytes_overflow_fail_closed
#assert_std3 CbbSpec.err_sticky
#assert_std3 CbsSpec.getU8_addU8_roundtrip
#assert_std3 CbsSpec.getU16_addU16_roundtrip
#assert_std3 CbsSpec.getU24_addU24_roundtrip
#assert_std3 CbsSpec.getBytes_append_roundtrip
#assert_std3 CbsSpec.cbb_u8_len_prefixed_roundtrip
#assert_std3 CbsSpec.cbb_u16_len_prefixed_roundtrip

end LeanQbe.T.Examples.BoringSsl.Ref

namespace LeanQbe.T.Examples.BoringSsl.Spec

export LeanQbe.T.Examples.BoringSsl.Ref (
  CbsSpec.getU8_short_none
  CbsSpec.getU16_short_none
  CbsSpec.getU24_short_none
  CbsSpec.getBytes_short_none
  CbbSpec.addBytes_overflow_fail_closed
  CbbSpec.err_sticky
  CbsSpec.getU8_addU8_roundtrip
  CbsSpec.getU16_addU16_roundtrip
  CbsSpec.getU24_addU24_roundtrip
  CbsSpec.getBytes_append_roundtrip
  CbsSpec.cbb_u8_len_prefixed_roundtrip
  CbsSpec.cbb_u16_len_prefixed_roundtrip
)

end LeanQbe.T.Examples.BoringSsl.Spec
