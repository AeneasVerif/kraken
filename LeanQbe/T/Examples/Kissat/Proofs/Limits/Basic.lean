/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared FrameCalc Helpers & `glue_used` Slot Lemmas (`Proofs.Limits.Basic`)

Pure helper lemmas for `u64Of32Pair`, `extGet64Val`, `extSet64List`, `GuPrefixPres`,
`ModeStateInitOk`, and `wp_val_group` shared across `Proofs/Limits/*.lean`
(`0` `Proof.*` imports, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

/-! ## 1. 64-Bit Split / Pack & `extSet64List` Helpers -/

public theorem u64Of32Pair_split (v : BitVec 64) :
    u64Of32Pair (v.setWidth 32) ((v >>> 32).setWidth 32) = v := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  by_cases h32 : k < 32
  · simp [u64Of32Pair, hk, h32]
  · simp [u64Of32Pair, hk, h32, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]

public theorem u64Of32Pair_zeroExt (lo hi : BitVec 32) :
    (BitVec.zeroExtend 64 lo) ||| ((BitVec.zeroExtend 64 hi) <<< 32) = u64Of32Pair lo hi := by
  unfold u64Of32Pair
  rfl

public theorem extSet64List_length {gu : List (BitVec 32)} {idx : Nat} {val : BitVec 64}
    (hlen : gu.length = 64) :
    (extSet64List gu idx val).length = 64 := by
  simp [extSet64List, hlen]

public theorem extSet64List_getElem?_of_ne {gu : List (BitVec 32)} {idx j : Nat}
    {val : BitVec 64} (h1 : j ≠ idx) (h2 : j ≠ idx + 1) :
    (extSet64List gu idx val)[j]? = gu[j]? := by
  simp only [extSet64List]
  rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]

public theorem extSet64List_getElem_self {gu : List (BitVec 32)} {idx : Nat} {val : BitVec 64}
    (hidx : idx + 1 < gu.length) :
    extGet64Val (extSet64List gu idx val) idx = val := by
  unfold extGet64Val extSet64List
  have hlen1 : idx < (gu.set idx (val.setWidth 32)).length := by simp; omega
  have h1 : ((gu.set idx (val.setWidth 32)).set (idx + 1) ((val >>> 32).setWidth 32))[idx]? =
      some (val.setWidth 32) := by
    rw [List.getElem?_set_ne (by omega)]
    rw [List.getElem?_set_self (by omega)]
  have h2 : ((gu.set idx (val.setWidth 32)).set (idx + 1)
      ((val >>> 32).setWidth 32))[idx + 1]? = some ((val >>> 32).setWidth 32) := by
    rw [List.getElem?_set_self]
    simp; exact hidx
  simp [h1, h2, u64Of32Pair_split]

public theorem extGet64Val_eq_of_eq {gu gu' : List (BitVec 32)} {idx : Nat}
    (h0 : gu'[idx]? = gu[idx]?) (h1 : gu'[idx + 1]? = gu[idx + 1]?) :
    extGet64Val gu' idx = extGet64Val gu idx := by
  simp [extGet64Val, h0, h1]

/-! ## 2. `GuPrefixPres` & `ModeStateInitOk` Preservation -/

public theorem guPrefixPres_refl (gu : List (BitVec 32)) : GuPrefixPres gu gu :=
  fun _ _ => rfl

public theorem guPrefixPres_trans {gu1 gu2 gu3 : List (BitVec 32)}
    (h12 : GuPrefixPres gu1 gu2) (h23 : GuPrefixPres gu2 gu3) :
    GuPrefixPres gu1 gu3 :=
  fun j hj => (h23 j hj).trans (h12 j hj)

public theorem guPrefixPres_extSet64 {gu : List (BitVec 32)} {idx : Nat} {val : BitVec 64}
    (hidx : 36 ≤ idx) :
    GuPrefixPres gu (extSet64List gu idx val) := by
  intro j hj
  exact extSet64List_getElem?_of_ne (by omega) (by omega)

public theorem modeStateInitOk_extSet64_self {gu : List (BitVec 32)}
    (hlen : gu.length = 64) :
    ModeStateInitOk (extSet64List gu guMagicIdx searchMagic) := by
  refine ⟨extSet64List_length hlen, ?_⟩
  exact extSet64List_getElem_self (by simp [hlen, guMagicIdx])

public theorem modeStateInitOk_extSet64_ge38 {gu : List (BitVec 32)} {idx : Nat}
    {val : BitVec 64} (hok : ModeStateInitOk gu) (hidx : 38 ≤ idx) :
    ModeStateInitOk (extSet64List gu idx val) := by
  refine ⟨extSet64List_length hok.1, ?_⟩
  have h0 : (extSet64List gu idx val)[guMagicIdx]? = gu[guMagicIdx]? :=
    extSet64List_getElem?_of_ne (by simp [guMagicIdx]; omega) (by simp [guMagicIdx]; omega)
  have h1 : (extSet64List gu idx val)[guMagicIdx + 1]? = gu[guMagicIdx + 1]? :=
    extSet64List_getElem?_of_ne (by simp [guMagicIdx]; omega) (by simp [guMagicIdx]; omega)
  rw [extGet64Val_eq_of_eq h0 h1]
  exact hok.2

/-- Abstract extra-frame variant of `extGet64Spec` parameterized by
`(Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)`. -/
@[expose] public def extGet64SpecWith (Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) :
    Spec [i64, i64] [i64] :=
  fun (hp, idx, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      Inv hp h Fr ∧ gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ Fr ⋆ R) m ∧
      Q (if idx.toNat < 63 then extGet64Val gu idx.toNat else 0#64, ()) m

/-- Abstract extra-frame variant of `extSet64Spec` parameterized by `Inv`. -/
@[expose] public def extSet64SpecWith (Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop) :
    Spec [i64, i64, i64] [] :=
  fun (hp, idx, val, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      Inv hp h Fr ∧ gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ Fr ⋆ R) m ∧
      ∀ m',
        let gu' := if idx.toNat < 63 then extSet64List gu idx.toNat val else gu
        (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ Fr ⋆ R) m' → Q () m'

/-- Abstract extra-frame variant of `modeStateInitSpec` parameterized by `Inv` and `PHdr`. -/
@[expose] public def modeStateInitSpecWith (Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (PHdr : FullHdr → FullHdr → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      Inv hp h Fr ∧ gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ Fr ⋆ R) m ∧
      ∀ h' gu' Fr' m', PHdr h h' → Inv hp h' Fr' → h'.glue_used = h.glue_used →
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ Fr' ⋆ R) m' → Q () m'

/-- Abstract extra-frame variant of `swapAveragesSpec` parameterized by `Inv` and `PHdr`. -/
@[expose] public def swapAveragesSpecWith (Inv : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop)
    (PHdr : FullHdr → FullHdr → Prop) : Spec [i64, i64, i64] [] :=
  fun (hp, _old_m, new_m, ()) m Q _ =>
    ∃ (h : FullHdr) (gu : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      Inv hp h Fr ∧ gu.length = 64 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆ Fr ⋆ R) m ∧
      ∀ h_b (fb fe sb se : BitVec 64) (gu' : List (BitVec 32)) Fr' m',
        let st' := if new_m ≠ 0#64 then 1#64 else 0#64
        let h' :=
          ((((h_b.set_stable st').set_ema_fast_biased fb).set_ema_fast_exp fe).set_ema_slow_biased
            sb).set_ema_slow_exp se
        PHdr h h_b → Inv hp h_b Fr' → h_b.glue_used = h.glue_used →
        GuPrefixPres gu gu' → ModeStateInitOk gu' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.glue_used gu' ⋆ Fr' ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Proofs.Limits
