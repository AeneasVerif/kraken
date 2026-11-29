/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Header
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3

/-!
# Canonical `Spec` Table for `Kissat/Src/Limits.lean` (`15` fns)

Canonical contracts (`Spec` + `Spec.XFree` + `specs_sigs` + `specs_nodup`) for the `15` functions
in `Kissat/Src/Limits.lean`, reusing `Proof.Spec` contracts where already defined
(`fullIsqrtSpec`, `fullIlog10Spec`, `fullTickRelSpec`, `fullEmaUpdateSpec`, `fullSortU32Spec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Limits.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proof.Spec

public section

/-! ## M7 State / Scratch Constants & Helpers -/

@[expose] def m7SearchMagic : BitVec 64 := 0x4D37534541524348#64
@[expose] def m7EmaInitExp : BitVec 64 := 0x3FF0000000000000#64
@[expose] def m7LcgMul : BitVec 64 := 6364136223846793005#64
@[expose] def m7LcgInc : BitVec 64 := 1442695040888963407#64

@[expose] def m7GuMagicIdx : Nat := 36
@[expose] def m7GuEmaMaskIdx : Nat := 38
@[expose] def m7GuEma0FbIdx : Nat := 40
@[expose] def m7GuEma0FeIdx : Nat := 42
@[expose] def m7GuEma0SbIdx : Nat := 44
@[expose] def m7GuEma0SeIdx : Nat := 46
@[expose] def m7GuEma1FbIdx : Nat := 48
@[expose] def m7GuEma1FeIdx : Nat := 50
@[expose] def m7GuEma1SbIdx : Nat := 52
@[expose] def m7GuEma1SeIdx : Nat := 54
@[expose] def m7GuRandecRemIdx : Nat := 56
@[expose] def m7GuRandecLimIdx : Nat := 58
@[expose] def m7GuRandecSeqIdx : Nat := 60
@[expose] def m7GuRandecConflIdx : Nat := 62

@[expose] def u64Of32Pair (lo hi : BitVec 32) : BitVec 64 :=
  lo.setWidth 64 ||| (hi.setWidth 64 <<< 32)

@[expose] def m7Get64Val (gu : List (BitVec 32)) (idx : Nat) : BitVec 64 :=
  u64Of32Pair (gu[idx]?.getD 0#32) (gu[idx + 1]?.getD 0#32)

@[expose]
def m7Set64List (gu : List (BitVec 32)) (idx : Nat) (val : BitVec 64) : List (BitVec 32) :=
  (gu.set idx (val.setWidth 32)).set (idx + 1) ((val >>> 32).setWidth 32)

@[expose] def m7LcgNextVal (rng : BitVec 64) : BitVec 64 :=
  rng * m7LcgMul + m7LcgInc

@[expose] def M7StateInitOk (gu : List (BitVec 32)) : Prop :=
  gu.length = 64 ∧ m7Get64Val gu m7GuMagicIdx = m7SearchMagic

/-! ## Canonical Per-Function `Spec`s (`10` local + `5` re-exported from `Proof.Spec`) -/

@[expose] def schedScaleDeltaSpec : Spec [i64, i64] [i64] :=
  fun (h, _base, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ (FullMem c s ⋆ R) m ∧ ∀ delta : BitVec 64, Q (delta, ()) m

@[expose] def m7FillU64Spec : Spec [i64, i64, i64] [] :=
  fun (dst, n, val, ()) m Q _ =>
    ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop),
      n.toNat ≤ xs.length ∧ n.toNat + 4 < 2 ^ 64 ∧ (array64 dst xs ⋆ R) m ∧
      ∀ m', (array64 dst (List.replicate n.toNat val ++ xs.drop n.toNat) ⋆ R) m' → Q () m'

@[expose] def schedMaxU64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ => Q (if b < a then a else b, ()) m

@[expose] def schedElimDticksSpec : Spec [i64, .bool] [i64] :=
  fun (h, _initial, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ (FullMem c s ⋆ R) m ∧ ∀ dticks : BitVec 64, Q (dticks, ()) m

@[expose] def m7LcgNextSpec : Spec [i64] [i64] :=
  fun (h, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ (FullMem c s ⋆ R) m ∧
      ∀ m',
        let rng' := m7LcgNextVal s.scratch.rng_state
        let s' : FullState := { s with scratch := { s.scratch with rng_state := rng' } }
        (FullMem c s' ⋆ R) m' → Q (rng' >>> 32, ()) m'

@[expose] def m7Get64Spec : Spec [i64, i64] [i64] :=
  fun (h, idx, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ (FullMem c s ⋆ R) m ∧
      Q (if idx.toNat < 63 then m7Get64Val s.scratch.glue_used idx.toNat else 0#64, ()) m

@[expose] def m7Set64Spec : Spec [i64, i64, i64] [] :=
  fun (h, idx, val, ()) m Q _ =>
    ∃ (c : FullCfg) (s : FullState) (R : Mem 64 → Prop),
      h = c.hdr ∧ s.LengthsOk c ∧ (FullMem c s ⋆ R) m ∧
      ∀ m',
        let gu' := if idx.toNat < 63 then m7Set64List s.scratch.glue_used idx.toNat val
                   else s.scratch.glue_used
        let s' : FullState := { s with scratch := { s.scratch with glue_used := gu' } }
        (FullMem c s' ⋆ R) m' → Q () m'

@[expose] def step13M7StateInitSpec : Spec [i64] [] :=
  SafetySlice.spec fullSafetySlice
    (fun c (h, ()) _ => h = c.hdr)
    (fun _ _ _ s s' =>
      FullExtScratchPres s s' ∧ GuPrefixPres s s' ∧ M7StateInitOk s'.scratch.glue_used)

@[expose] def step13EmaSwapSpec : Spec [i64, i64, i64] [] :=
  SafetySlice.spec fullSafetySlice
    (fun c (h, _, _, ()) _ => h = c.hdr)
    (fun _ _ _ s s' =>
      FullExtScratchPres s s' ∧ GuPrefixPres s s' ∧ M7StateInitOk s'.scratch.glue_used)

/-- Canonical spec table for `Src.Limits.fns` (`15` functions, 1:1 order). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_isqrt",          [i64],           [i64], fullIsqrtSpec,       true⟩
  , ⟨"kissat_ilog10",         [i64],           [i64], fullIlog10Spec,      true⟩
  , ⟨"kissat_tick_reluctant",       [i64],           [],    fullTickRelSpec,     true⟩
  , ⟨"kissat_scale_delta_probe", [i64, i64],      [i64], schedScaleDeltaSpec, true⟩
  , ⟨"kissat_update_smooth",     [i64, i64],      [],    fullEmaUpdateSpec,   true⟩
  , ⟨"kissat_scale_delta",    [i64, i64],      [i64], schedScaleDeltaSpec, true⟩
  , ⟨"kissat_fill_u64",    [i64, i64, i64], [],    m7FillU64Spec,       true⟩
  , ⟨"kissat_sort_u32",       [i64, i32],      [],    fullSortU32Spec,     true⟩
  , ⟨"kissat_max_u64",        [i64, i64],      [i64], schedMaxU64Spec,     true⟩
  , ⟨"kissat_elim_delta_ticks",    [i64, .bool],    [i64], schedElimDticksSpec, true⟩
  , ⟨"kissat_lcg_next",    [i64],           [i64], m7LcgNextSpec,       true⟩
  , ⟨"kissat_ext_get64",       [i64, i64],      [i64], m7Get64Spec,         true⟩
  , ⟨"kissat_ext_set64",       [i64, i64, i64], [],    m7Set64Spec,         true⟩
  , ⟨"kissat_mode_state_init",  [i64],           [],    step13M7StateInitSpec, true⟩
  , ⟨"kissat_swap_averages",    [i64, i64, i64], [],    step13EmaSwapSpec,   true⟩ ]

/-! ## `XFree` Proofs & Table Invariants -/

theorem fullIsqrtSpec_xfree : fullIsqrtSpec.XFree := by xfree
theorem fullIlog10Spec_xfree : fullIlog10Spec.XFree := by xfree
theorem fullTickRelSpec_xfree : fullTickRelSpec.XFree := by xfree
theorem schedScaleDeltaSpec_xfree : schedScaleDeltaSpec.XFree := by xfree
theorem fullEmaUpdateSpec_xfree : fullEmaUpdateSpec.XFree := by xfree
theorem m7FillU64Spec_xfree : m7FillU64Spec.XFree := by xfree
theorem fullSortU32Spec_xfree : fullSortU32Spec.XFree := by xfree
theorem schedMaxU64Spec_xfree : schedMaxU64Spec.XFree := by xfree
theorem schedElimDticksSpec_xfree : schedElimDticksSpec.XFree := by xfree
theorem m7LcgNextSpec_xfree : m7LcgNextSpec.XFree := by xfree
theorem m7Get64Spec_xfree : m7Get64Spec.XFree := by xfree
theorem m7Set64Spec_xfree : m7Set64Spec.XFree := by xfree
theorem step13M7StateInitSpec_xfree : step13M7StateInitSpec.XFree := by xfree
theorem step13EmaSwapSpec_xfree : step13EmaSwapSpec.XFree := by xfree

theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact fullIsqrtSpec_xfree
  · exact fullIlog10Spec_xfree
  · exact fullTickRelSpec_xfree
  · exact schedScaleDeltaSpec_xfree
  · exact fullEmaUpdateSpec_xfree
  · exact schedScaleDeltaSpec_xfree
  · exact m7FillU64Spec_xfree
  · exact fullSortU32Spec_xfree
  · exact schedMaxU64Spec_xfree
  · exact schedElimDticksSpec_xfree
  · exact m7LcgNextSpec_xfree
  · exact m7Get64Spec_xfree
  · exact m7Set64Spec_xfree
  · exact step13M7StateInitSpec_xfree
  · exact step13EmaSwapSpec_xfree

theorem specs_sigs : specs.map SpecEntry.sig = Src.Limits.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

/-! ## Pure `glue_used` / `u64Of32Pair` Helper Lemmas -/

theorem u64Of32Pair_split (v : BitVec 64) :
    u64Of32Pair (v.setWidth 32) ((v >>> 32).setWidth 32) = v := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  by_cases h32 : k < 32
  · simp [u64Of32Pair, hk, h32]
  · simp [u64Of32Pair, hk, h32, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]

theorem m7Set64List_length (gu : List (BitVec 32)) (idx : Nat) (val : BitVec 64) :
    (m7Set64List gu idx val).length = gu.length := by
  simp [m7Set64List]

theorem m7Set64List_get_lt {gu : List (BitVec 32)} {idx k : Nat} (val : BitVec 64) (hk : k < idx) :
    (m7Set64List gu idx val)[k]? = gu[k]? := by
  unfold m7Set64List
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

theorem m7Get64Val_set64_self {gu : List (BitVec 32)} {idx : Nat} (val : BitVec 64)
    (hi : idx + 1 < gu.length) :
    m7Get64Val (m7Set64List gu idx val) idx = val := by
  unfold m7Get64Val m7Set64List
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
    List.getElem?_set_self (by simp; omega)]
  exact u64Of32Pair_split val

theorem m7Get64Val_set64_ne {gu : List (BitVec 32)} {i j : Nat} (val : BitVec 64)
    (hdisj : i + 1 < j ∨ j + 1 < i) :
    m7Get64Val (m7Set64List gu i val) j = m7Get64Val gu j := by
  unfold m7Get64Val m7Set64List
  have h1 : i ≠ j := by omega
  have h2 : i + 1 ≠ j := by omega
  have h3 : i ≠ j + 1 := by omega
  have h4 : i + 1 ≠ j + 1 := by omega
  rw [List.getElem?_set_ne h2, List.getElem?_set_ne h1,
    List.getElem?_set_ne h4, List.getElem?_set_ne h3]

theorem M7StateInitOk.of_set64 {gu : List (BitVec 32)} (h : M7StateInitOk gu)
    {idx : Nat} (hidx : 38 ≤ idx) (val : BitVec 64) :
    M7StateInitOk (m7Set64List gu idx val) := by
  refine ⟨by rw [m7Set64List_length]; exact h.1, ?_⟩
  change m7Get64Val (m7Set64List gu idx val) m7GuMagicIdx = m7SearchMagic
  rw [m7Get64Val_set64_ne val (by dsimp only [m7GuMagicIdx]; omega)]
  exact h.2

end -- public section

end LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
